import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Criterion
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.LoopingReplacement

/-!
# Maps onto the fully dualizable objects detected on pieces

In any universe, natural maps keep fully dualizable objects, which form whole components of the
space of objects of a symmetric monoidal complete n-fold Segal space.  A map to the space of
objects with fully dualizable values is a weak equivalence onto them as soon as each lifting
problem against a boundary comes from such a weak equivalence for a piece.

## Main results

* `CobordismLurie.AnyUniverse.exists_equivalence_fullyDualizableCore_of_pieces`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {n : ℕ} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The map of spaces of objects given by a natural map. -/
abbrev coreMap (G : A ⟶ C) : (A.obj (1 : ℕ)).core ⟶ (C.obj (1 : ℕ)).core :=
  (G.app (1 : ℕ)).app (op (zeroIndex n))

/-- Natural maps keep fully dualizable objects. -/
theorem isFullyDualizable_map (G : A ⟶ C) {x : (A.obj (1 : ℕ)).Obj}
    (h : IsFullyDualizable A x) : IsFullyDualizable C ((coreMap G).app (op ⦋0⦌) x) := by
  obtain ⟨D, F, d, hD, hd, he⟩ := h
  exact ⟨D, F ≫ G, d, hD, hd, IsEquivalentObj.map (G.app (1 : ℕ)) he⟩

/-- The fully dualizable objects form whole path components. -/
theorem fullyDualizableCore_eq_components (hC : IsSymmetricMonoidalComplete C) :
    fullyDualizableCore C hC = componentsSubcomplex (C.obj (1 : ℕ)).core
      {c | ∃ x : (C.obj (1 : ℕ)).Obj, SSet.π₀.mk x = c ∧ IsFullyDualizable C x} := by
  ext L s
  constructor
  · intro h v
    exact ⟨_, rfl, h (SimplexCategory.const ⦋0⦌ L.unop v)⟩
  · intro h v
    rw [SimplexCategory.eq_const_of_zero v]
    obtain ⟨x, hx, D, F, d, hD, hd, he⟩ := h (v.toOrderHom 0)
    exact ⟨D, F, d, hD, hd, IsEquivalentObj.trans_of_isNFoldSegal (hC.1.1 _) he
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 hx)⟩

/-- The space of fully dualizable objects is a Kan complex. -/
theorem kanComplex_fullyDualizableCore (hC : IsSymmetricMonoidalComplete C) :
    SSet.KanComplex (fullyDualizableCore C hC : SSet.{u}) := by
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := (hC.2 _).2.1 (zeroIndex n)
  rw [fullyDualizableCore_eq_components hC]
  exact kanComplex_componentsSubcomplex _

/-- A map whose values at vertices are fully dualizable takes its values among the fully
dualizable objects. -/
theorem range_le_fullyDualizableCore (hC : IsSymmetricMonoidalComplete C) {T : SSet.{u}}
    (f : T ⟶ (C.obj (1 : ℕ)).core) (h : ∀ z, IsFullyDualizable C (f.app (op ⦋0⦌) z)) :
    SSet.Subcomplex.range f ≤ fullyDualizableCore C hC := by
  rintro L _ ⟨x, rfl⟩ v
  rw [← NatTrans.naturality_apply f]
  exact h _

/-- A map into the fully dualizable objects has fully dualizable values at vertices. -/
theorem isFullyDualizable_ι_app (hC : IsSymmetricMonoidalComplete C)
    (a : (fullyDualizableCore C hC : SSet.{u}) _⦋0⦌) :
    IsFullyDualizable C ((fullyDualizableCore C hC).ι.app (op ⦋0⦌) a) := by
  have h := a.2 (𝟙 _)
  rwa [op_id, CategoryTheory.Functor.map_id] at h

/-- **Detection on pieces**: a map to the space of objects with fully dualizable values is a weak
equivalence onto the fully dualizable objects when each of its lifting problems against a
boundary comes from a weak equivalence of Kan complexes over a monomorphism to fully dualizable
objects. -/
theorem exists_equivalence_fullyDualizableCore_of_pieces (hC : IsSymmetricMonoidalComplete C)
    {W : SSet.{u}} [SSet.KanComplex W] (f : W ⟶ (C.obj (1 : ℕ)).core)
    (hval : ∀ z, IsFullyDualizable C (f.app (op ⦋0⦌) z))
    (h : ∀ (l : ℕ) (σ : (∂Δ[l] : SSet.{u}) ⟶ W) (τ : Δ[l] ⟶ (C.obj (1 : ℕ)).core),
      (∀ v, IsFullyDualizable C (τ.app (op ⦋0⦌) v)) → σ ≫ f = ∂Δ[l].ι ≫ τ →
      ∃ (W' B' : SSet.{u}) (_ : SSet.KanComplex W') (_ : SSet.KanComplex B') (φ : W' ⟶ B')
        (p : W' ⟶ W) (q : B' ⟶ (C.obj (1 : ℕ)).core),
        Mono q ∧ (∀ b, IsFullyDualizable C (q.app (op ⦋0⦌) b)) ∧ IsWeakEquivalence φ ∧
        p ≫ f = φ ≫ q ∧
        ∃ (σ' : (∂Δ[l] : SSet.{u}) ⟶ W') (τ' : Δ[l] ⟶ B'), σ' ≫ p = σ ∧ τ' ≫ q = τ) :
    ∃ φ : W ⟶ (fullyDualizableCore C hC : SSet.{u}),
      φ ≫ (fullyDualizableCore C hC).ι = f ∧ IsWeakEquivalence φ := by
  have := kanComplex_fullyDualizableCore hC
  let φC := SSet.Subcomplex.lift f (range_le_fullyDualizableCore hC f hval)
  have hφC : φC ≫ (fullyDualizableCore C hC).ι = f := SSet.Subcomplex.lift_ι _ _
  refine ⟨φC, hφC, isWeakEquivalence_of_factors φC fun l σ τ w => ?_⟩
  obtain ⟨W', B', _, _, φ, p, q, hm, hq, hφ, hp, σ', τ', hσ', hτ'⟩ :=
    h l σ (τ ≫ (fullyDualizableCore C hC).ι) (fun v => isFullyDualizable_ι_app hC _) (by
      rw [← hφC, reassoc_of% w])
  let q' := SSet.Subcomplex.lift q (range_le_fullyDualizableCore hC q hq)
  have hq' : q' ≫ (fullyDualizableCore C hC).ι = q := SSet.Subcomplex.lift_ι _ _
  refine ⟨W', B', inferInstance, inferInstance, φ, p, q', hφ, ?_, σ', τ', hσ', ?_, ?_⟩
  · rw [← cancel_mono (fullyDualizableCore C hC).ι, Category.assoc, Category.assoc, hφC, hq', hp]
  · rw [← cancel_mono (fullyDualizableCore C hC).ι, Category.assoc, hq', hτ']
  · rw [← cancel_mono q, Category.assoc, Category.assoc, ← hp, reassoc_of% hσ', ← hφC,
      reassoc_of% w, ← hτ']

end CobordismLurie.AnyUniverse
