/-
2-cartesian squares of stacks.
-/
import Canon.AlgebraicGeometry.Perfectoid.Diamond.SolidKernel
import Canon.Lemmas.ComplementaryLemmas.TwoFiberProduct.Triples

/-!
# 2-cartesian squares of stacks

A square of stacks is 2-cartesian when it is a 2-pullback over every `T`.
-/

universe v u

open CategoryTheory Limits Opposite
open Limits.CategoricalPullback
open CategoryTheory.Functor (fiberProduct fiberProductFst fiberProductSnd isosCat isosCatEnds
  fiberProductLiftOfIso)

namespace ComplementaryLemmas.TwoFiberProduct

variable {C : Type u} [Category.{v} C] {W X Y S : Cᵒᵖ ⥤ Cat.{v, v}}

/-- The isomorphism `f (a w) ≅ g (b w)` of a family of isomorphisms. -/
noncomputable def cell {f : X ⟶ S} {g : Y ⟶ S} {a : W ⟶ X} {b : W ⟶ Y} {c : W ⟶ S.isosCat}
    (hc : c ≫ S.isosCatEnds = prod.lift (a ≫ f) (b ≫ g)) (T : Cᵒᵖ) :
    W.obj T ⥤ (f.app T).toFunctor ⊡ (g.app T).toFunctor :=
  lift (c.app T).toFunctor (a.app T).toFunctor (b.app T).toFunctor
    (congrArg (fun k => (k.app T).toFunctor) (by
      rw [← isosCatEnds_fst, ← Category.assoc, hc, prod.lift_fst] : c ≫ isosSrc S = a ≫ f))
    (congrArg (fun k => (k.app T).toFunctor) (by
      rw [← isosCatEnds_snd, ← Category.assoc, hc, prod.lift_snd] : c ≫ isosTgt S = b ≫ g))

theorem lift_comp_toTriples {f : X ⟶ S} {g : Y ⟶ S} {a : W ⟶ X} {b : W ⟶ Y} {c : W ⟶ S.isosCat}
    (hc : c ≫ S.isosCatEnds = prod.lift (a ≫ f) (b ≫ g)) (T : Cᵒᵖ) :
    ((fiberProductLiftOfIso f g a b c hc).app T).toFunctor ⋙ toTriples f g T = cell hc T := by
  refine functor_ext ?_ ?_ ?_
  · exact congrArg (fun k => (k.app T).toFunctor) (show fiberProductLiftOfIso f g a b c hc ≫
      fiberProductFst f g = a from (pullback.lift_snd_assoc _ _ _ _).trans (prod.lift_fst _ _))
  · exact congrArg (fun k => (k.app T).toFunctor) (show fiberProductLiftOfIso f g a b c hc ≫
      fiberProductSnd f g = b from (pullback.lift_snd_assoc _ _ _ _).trans (prod.lift_snd _ _))
  · refine ((congrArg (((fiberProductLiftOfIso f g a b c hc).app T).toFunctor ⋙ ·)
      (toTriples_toIsos f g T)).trans ?_).trans (lift_toIsos _ _ _ _ _).symm
    exact congrArg (fun k => (k.app T).toFunctor) (show fiberProductLiftOfIso f g a b c hc ≫
      isoPart f g = c from pullback.lift_fst _ _ _)

theorem isEquivalence_lift_iff {f : X ⟶ S} {g : Y ⟶ S} {a : W ⟶ X} {b : W ⟶ Y} {c : W ⟶ S.isosCat}
    (hc : c ≫ S.isosCatEnds = prod.lift (a ≫ f) (b ≫ g)) (T : Cᵒᵖ) :
    ((fiberProductLiftOfIso f g a b c hc).app T).toFunctor.IsEquivalence ↔
      IsCatPullback (a.app T).toFunctor (b.app T).toFunctor (f.app T).toFunctor (g.app T).toFunctor
        fun w => ((cell hc T).obj w).iso := by
  have := isEquivalence_toTriples f g T
  refine Iff.trans ?_ (isEquivalence_iff (cell hc T))
  rw [← lift_comp_toTriples hc T]
  exact ⟨fun h => inferInstance, fun h => Functor.isEquivalence_of_comp_right _ (toTriples f g T)⟩

theorem eqToIso_refl_eqToIso {𝒞 : Type*} [Category* 𝒞] {x y z : 𝒞} (h : x = y) (h' : y = z) :
    eqToIso h ≪≫ Iso.refl y ≪≫ eqToIso h' = eqToIso (h.trans h') := by
  subst h h'
  simp

/-- A commutative square that is a 2-pullback over every `T` is 2-cartesian. -/
theorem isTwoCartesian_of_comm {f : X ⟶ S} {g : Y ⟶ S} {a : W ⟶ X} {b : W ⟶ Y} (h : a ≫ f = b ≫ g)
    (H : ∀ T : Cᵒᵖ, IsCatPullback (a.app T).toFunctor (b.app T).toFunctor (f.app T).toFunctor
      (g.app T).toFunctor fun w =>
        eqToIso (congrArg (fun k => (k.app T).toFunctor.obj w) h)) :
    IsTwoCartesian a b f g := by
  have e : Functor.isosCatIdNat S ≫ S.isosCatEnds = prod.lift (𝟙 S) (𝟙 S) := by
    apply prod.hom_ext <;>
    · simp only [isosCatEnds, Category.assoc, prod.lift_fst, prod.lift_snd]
      rfl
  have hc : ((a ≫ f) ≫ Functor.isosCatIdNat S) ≫ S.isosCatEnds = prod.lift (a ≫ f) (b ≫ g) := by
    rw [Category.assoc, e, prod.comp_lift, Category.comp_id, h]
  refine ⟨_, hc, fun T => (isEquivalence_lift_iff hc T).2 ?_⟩
  have key (w : W.obj T) : ((cell hc T).obj w).iso =
      eqToIso (congrArg (fun k => (k.app T).toFunctor.obj w) h) :=
    eqToIso_refl_eqToIso _ _
  rw [funext key]
  exact H T

theorem map_eqToHom {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {F G : 𝒞 ⥤ 𝒟} (h : F = G) {x y : 𝒞}
    (m : x ⟶ y) (hx : F.obj x = G.obj x) (hy : F.obj y = G.obj y) :
    F.map m ≫ eqToHom hy = eqToHom hx ≫ G.map m := by
  subst h
  simp

variable (f : X ⟶ S) (g : Y ⟶ S)

/-- A map `s` into the 2-fibre product of `f` and `g` over a map `δ` with `f ∘ δ` an equivalence is
the base change of `δ` when `s` is an equivalence onto the second factor. -/
theorem isTwoCartesian_fst {E V : Cᵒᵖ ⥤ Cat.{v, v}} (δ : E ⟶ X) (t : V ⟶ E)
    (s : V ⟶ fiberProduct f g) (h : t ≫ δ = s ≫ fiberProductFst f g)
    (h₁ : ∀ T : Cᵒᵖ, ((δ ≫ f).app T).toFunctor.IsEquivalence)
    (h₂ : ∀ T : Cᵒᵖ, ((s ≫ fiberProductSnd f g).app T).toFunctor.IsEquivalence) :
    IsTwoCartesian t s δ (fiberProductFst f g) := by
  refine isTwoCartesian_of_comm h fun T => ?_
  have e : ((δ.app T).toFunctor ⋙ (f.app T).toFunctor).IsEquivalence := h₁ T
  have e' : ((s.app T).toFunctor ⋙ ((fiberProductSnd f g).app T).toFunctor).IsEquivalence := h₂ T
  have nat {v v' : V.obj T} (m : v ⟶ v') := map_eqToHom
    (congrArg (fun k => (k.app T).toFunctor) h) m
    (congrArg (fun k => (k.app T).toFunctor.obj v) h)
    (congrArg (fun k => (k.app T).toFunctor.obj v') h)
  exact (isCatPullback_fiberProduct f g T).cancel
    (.of_isEquivalence fun m => (isCatPullback_fiberProduct f g T).nat_comp
      (E := (δ.app T).toFunctor) (A := (t.app T).toFunctor) (B := (s.app T).toFunctor)
      (j := fun v => eqToIso (congrArg (fun k => (k.app T).toFunctor.obj v) h)) m (nat m)) nat

/-- A map `s` into the 2-fibre product of `f` and `g` over a map `δ` with `g ∘ δ` an equivalence is
the base change of `δ` when `s` is an equivalence onto the first factor. -/
theorem isTwoCartesian_snd {E V : Cᵒᵖ ⥤ Cat.{v, v}} (δ : E ⟶ Y) (t : V ⟶ E)
    (s : V ⟶ fiberProduct f g) (h : t ≫ δ = s ≫ fiberProductSnd f g)
    (h₁ : ∀ T : Cᵒᵖ, ((δ ≫ g).app T).toFunctor.IsEquivalence)
    (h₂ : ∀ T : Cᵒᵖ, ((s ≫ fiberProductFst f g).app T).toFunctor.IsEquivalence) :
    IsTwoCartesian t s δ (fiberProductSnd f g) := by
  refine isTwoCartesian_of_comm h fun T => ?_
  have e : ((δ.app T).toFunctor ⋙ (g.app T).toFunctor).IsEquivalence := h₁ T
  have e' : ((s.app T).toFunctor ⋙ ((fiberProductFst f g).app T).toFunctor).IsEquivalence := h₂ T
  have nat {v v' : V.obj T} (m : v ⟶ v') := map_eqToHom
    (congrArg (fun k => (k.app T).toFunctor) h) m
    (congrArg (fun k => (k.app T).toFunctor.obj v) h)
    (congrArg (fun k => (k.app T).toFunctor.obj v') h)
  exact (isCatPullback_fiberProduct f g T).flip.cancel
    (.of_isEquivalence fun m => (isCatPullback_fiberProduct f g T).flip.nat_comp
      (E := (δ.app T).toFunctor) (A := (t.app T).toFunctor) (B := (s.app T).toFunctor)
      (j := fun v => eqToIso (congrArg (fun k => (k.app T).toFunctor.obj v) h)) m (nat m)) nat

end ComplementaryLemmas.TwoFiberProduct
