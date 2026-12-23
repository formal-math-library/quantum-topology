import Canon.Bridge.Proofs.TensorCat.TC.Universe.Fibration.Trivial

/-!
# Restriction along an acyclic monomorphism

For a Kan complex as target, restriction of simplicial sets of maps along a monomorphism which is
a weak equivalence is a trivial fibration.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {A B K Z : SSet.{u}}

/-- The product with a fixed simplicial set on the other side preserves weak equivalences. -/
theorem IsWeakEquivalence.whiskerRight {f : A ⟶ B} (hf : IsWeakEquivalence f) (K : SSet.{u}) :
    IsWeakEquivalence (f ▷ K) := by
  have e : f ▷ K = (β_ A K).hom ≫ K ◁ f ≫ (β_ K B).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry,
      Category.comp_id]
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp ((hf.whiskerLeft K).comp (IsWeakEquivalence.of_isIso _))

/-- Currying respects homotopy of maps to a Kan complex. -/
theorem IsHomotopic.curry [SSet.KanComplex Z] {u v : A ⊗ K ⟶ Z} (h : IsHomotopic u v) :
    IsHomotopic (MonoidalClosed.curry u) (MonoidalClosed.curry v) := by
  obtain ⟨H, h₀, h₁⟩ := h.exists_homotopy
  refine .of_homotopy (MonoidalClosed.curry ((α_ A K Δ[1]).inv ≫ H)) ?_ ?_
  · rw [← curry_natural_left, ← h₀]
    congr 1
  · rw [← curry_natural_left, ← h₁]
    congr 1

/-- Restriction along a monomorphism which is a weak equivalence, with a Kan complex as target, is
a trivial fibration. -/
theorem rlp_monomorphisms_pre_app_of_isWeakEquivalence (i : A ⟶ B) [Mono i]
    (hi : IsWeakEquivalence i) (hZ : SSet.KanComplex Z) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app Z) := by
  let p := (MonoidalClosed.pre i).app Z
  have := hZ
  have : Fibration p := by
    let : MonoidalClosed SSet.{u} := FunctorToTypes.monoidalClosed
    exact SSet.fibration_pullbackObjObjπ
      (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom i (terminal.from Z)
        terminalIsTerminal)
  have hm : ∀ L : SSet.{u}, Mono (i ▷ L) := fun L ↦ ⟨fun f g w ↦
    CartesianMonoidalCategory.hom_ext _ _
      ((cancel_mono i).1 (by simpa using w =≫ CartesianMonoidalCategory.fst _ _))
      (by simpa using w =≫ CartesianMonoidalCategory.snd _ _)⟩
  have := hm ((ihom A).obj Z)
  obtain ⟨v, hv⟩ := exists_extension_of_isWeakEquivalence (Z := Z) (i ▷ (ihom A).obj Z)
    (hi.whiskerRight _) ((ihom.ev A).app Z)
  have hg : MonoidalClosed.curry v ≫ p = 𝟙 _ := uncurry_injective (by
    rw [uncurry_pre_app, uncurry_curry, hv, uncurry_id_eq_ev])
  have hh : IsHomotopic (MonoidalClosed.uncurry (p ≫ MonoidalClosed.curry v))
      ((ihom.ev B).app Z) := by
    refine (hi.whiskerRight ((ihom B).obj Z) Z hZ).1 ?_
    rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex, uncurry_natural_left, uncurry_curry,
      ← whisker_exchange_assoc, hv, ← uncurry_eq]
    exact congrArg (fun t ↦ SSet.π₀.mk (ihomVertex t)) (uncurry_pre i Z)
  have := hh.curry
  rw [curry_uncurry, ← uncurry_id_eq_ev, curry_uncurry] at this
  exact (IsWeakEquivalence.of_isHomotopic this (.of_eq hg)).rlp_of_fibration

end Canon
