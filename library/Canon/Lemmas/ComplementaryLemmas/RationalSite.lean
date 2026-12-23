import Canon.AlgebraicGeometry.Adic.PreAdicYoneda
import Canon.Lemmas.AdicSpace.IntegralElements
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Over

/-!
# Covers of a pair whose adic spectrum is a point or empty

* `CompleteHuberPair.eq_top_of_mem_rationalTopology`: a sieve that covers a complete Huber pair with
  exactly one point in its adic spectrum contains the identity.
* `CompleteHuberPair.bijective_toSheafify`: over such a pair, a functor and its sheafification agree.
* `CompleteHuberPair.bot_mem_rationalTopology`: the empty sieve covers a complete Huber pair whose
  adic spectrum is empty.
-/

open CategoryTheory Opposite Topology

universe u v

namespace ComplementaryLemmas.CompleteHuberPair

open _root_.CompleteHuberPair

/-- The pullback of a point of the adic spectrum along a map of complete Huber pairs. -/
theorem exists_comap {P Q : CompleteHuberPair.{u}} (f : P ⟶ Q) (x : Spa Q.pair) :
    ∃ y : Spa P.pair, ∀ a b, y.1.vle a b ↔ x.1.vle (Hom.toRingHom f a) (Hom.toRingHom f b) := by
  let _ := x.1
  let w := (ValuativeRel.valuation Q.carrier).comap (Hom.toRingHom f)
  have hw : ∀ a b, (ValuativeRel.ofValuation w).vle a b ↔
      x.1.vle (Hom.toRingHom f a) (Hom.toRingHom f b) := fun a b =>
    (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation Q.carrier) _ _).symm
  refine ⟨⟨ValuativeRel.ofValuation w, fun b => ?_, fun a ha => ?_⟩, hw⟩
  · simp only [hw]
    exact (x.2.1 _).preimage (Hom.continuous f)
  · rw [hw, map_one]
    exact x.2.2 _ (Hom.map_plus f a ha)

/-- The topology on complete Huber pairs in which a sieve covers if it contains all maps to pairs
whose adic spectrum is a point. -/
def pointTopology : GrothendieckTopology CompleteHuberPair.{u}ᵒᵖ where
  sieves X := {S | ∀ (P : CompleteHuberPair.{u}) (f : op P ⟶ X), Nonempty (Spa P.pair) →
    Subsingleton (Spa P.pair) → S f}
  top_mem' _ _ _ _ _ := trivial
  pullback_stable' X Y S g hS P f h h' := hS P (f ≫ g) h h'
  transitive' X S hS R hR P f h h' := by
    have := hR (hS P f h h') P (𝟙 _) h h'
    rwa [Sieve.pullback_apply, Category.id_comp] at this

theorem rationalCovers_subset_pointTopology (P : CompleteHuberPair.{u}) :
    rationalCovers P ⊆ pointTopology (op P) := by
  rintro _ ⟨I, Q, ι, T, s, hι, hcov, rfl⟩ R f ⟨x⟩ h
  obtain ⟨y, hy⟩ := exists_comap f.unop x
  obtain ⟨i, hi⟩ := hcov y
  obtain ⟨g, hg, -⟩ := (hι i).2.2 R f.unop fun z => by
    rw [Subsingleton.elim z x]
    refine ⟨fun t ht => (hy t _).1 (hi.1 t ht), fun h0 => hi.2 ((hy _ 0).2 ?_)⟩
    rwa [map_zero]
  exact ⟨_, g.op, (ι i).op, ⟨i⟩, by rw [← op_comp, hg]; rfl⟩

/-- A sieve that covers a complete Huber pair whose adic spectrum is a point contains all maps. -/
theorem eq_top_of_mem_rationalTopology {P : CompleteHuberPair.{u}} [h : Nonempty (Spa P.pair)]
    [h' : Subsingleton (Spa P.pair)] {S : Sieve (op P)} (hS : S ∈ rationalTopology (op P)) :
    S = ⊤ := by
  unfold rationalTopology at hS
  rw [GrothendieckTopology.mem_sInf] at hS
  exact Sieve.id_mem_iff_eq_top.1
    (hS pointTopology rationalCovers_subset_pointTopology P (𝟙 _) h h')

/-- The empty sieve covers a complete Huber pair whose adic spectrum is empty. -/
theorem bot_mem_rationalTopology {P : CompleteHuberPair.{u}} [IsEmpty (Spa P.pair)] :
    ⊥ ∈ rationalTopology (op P) := by
  unfold rationalTopology
  rw [GrothendieckTopology.mem_sInf]
  refine fun J hJ => hJ P ⟨PEmpty, PEmpty.elim, fun i => i.elim, PEmpty.elim, PEmpty.elim,
    fun i => i.elim, isEmptyElim, ?_⟩
  refine (eq_bot_iff.2 ?_).symm
  rintro _ _ ⟨_, _, _, ⟨i⟩, _⟩
  exact i.elim

/-- Over a complete Huber pair whose adic spectrum is a point, a functor and its sheafification
agree. -/
theorem bijective_toSheafify {P₀ : CompleteHuberPair.{u}}
    (F : (Over (op P₀))ᵒᵖ ⥤ Type (u + 1)) (X : Over (op P₀)) (h : Nonempty (Spa X.left.unop.pair))
    (h' : Subsingleton (Spa X.left.unop.pair)) :
    Function.Bijective ((toSheafify (rationalTopology.over (op P₀)) F).app (op X)) := by
  have key : ∀ S ∈ rationalTopology.over (op P₀) X, S = ⊤ := fun S hS =>
    (Sieve.overEquiv X).injective ((eq_top_of_mem_rationalTopology hS).trans
      (map_top (Sieve.overEquiv X)).symm)
  constructor
  · intro x y hxy
    have h1 : Presheaf.equalizerSieve (F := F) (X := op X) x y = ⊤ :=
      key _ (Presheaf.equalizerSieve_mem (rationalTopology.over (op P₀))
        (toSheafify (rationalTopology.over (op P₀)) F) x y hxy)
    exact (Presheaf.equalizerSieve_eq_top_iff _ _).1 h1
  · intro x
    have h1 := key _ (Presheaf.imageSieve_mem (rationalTopology.over (op P₀))
      (toSheafify (rationalTopology.over (op P₀)) F) x)
    obtain ⟨y, hy⟩ := Sieve.id_mem_iff_eq_top.2 h1
    exact ⟨y, hy.trans (by simp)⟩

end ComplementaryLemmas.CompleteHuberPair
