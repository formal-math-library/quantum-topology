/-
Parallel curves bound a surface of genus one exactly in genus two.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.ParallelRegion
import Canon.Lemmas.Checks.Surface.Proofs.ParallelPairs
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer

/-!
# Parallel curves as bounding pairs

The definition `Surface.IsGenusOneBoundingPair` does not exclude parallel curves.  Two curves of a
closed surface of genus `g` which cobound an annulus and do not separate bound a surface of genus
`g - 1` on the other side.  So they form a bounding pair of genus one in genus two and in no other
genus.

## Main statements

* `Checks.isGenusOneBoundingPair_iff_of_coboundAnnulus`: the criterion.
-/

open Set Function Topology Surface BordismPresentation.Markings

noncomputable section

namespace Checks

variable {X : Type} [TopologicalSpace X] {g : ℕ} {a b : Set X}

/-- Curves of a closed surface which cobound an annulus are levels of an open annulus. -/
private theorem isParallelIn_univ (hX : IsOfType X g 0 0) (h : CoboundAnnulus a b) :
    IsParallelIn univ a b := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hX (isOfType_of_homeomorph_standard (.refl _))
  have : T2Space X := e.symm.t2Space
  have hfc : IsClosedEmbedding f := hf.continuous.isClosedEmbedding hf.injective
  let γ : Fin 2 → Circle → standard g := ![fun z => e (f (z, 0)), fun z => e (f (z, 1))]
  obtain ⟨κ, hκ, hκd, hκ0⟩ := exists_collars (standardOrientation g) (by simp)
    (fun y => by
      obtain ⟨c, hc⟩ := StandardModel.exists_chart g y
      exact ⟨c.transHomeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, hc⟩)
    (γ := γ)
    (Fin.forall_fin_two.2 ⟨e.continuous.comp (hf.continuous.comp (by fun_prop)),
      e.continuous.comp (hf.continuous.comp (by fun_prop))⟩)
    (Fin.forall_fin_two.2 ⟨fun z w h => congrArg Prod.fst (hf.injective (e.injective h)),
      fun z w h => congrArg Prod.fst (hf.injective (e.injective h))⟩)
    (fun i j hij => disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨w, h⟩
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact one_ne_zero (congrArg Prod.snd (hf.injective (e.injective h)))
      · exact zero_ne_one (congrArg Prod.snd (hf.injective (e.injective h)))
      · exact hij rfl))
  -- the inside of the annulus
  have hX' : ∀ x : X, IsPlanarAt x := hX.isPlanarAt
  let u : Circle × ℝ → X := f ∘ Prod.map id unitInterval.sigmoid
  have hur : range u = f '' (univ ×ˢ Ioo 0 1) := by
    rw [range_comp, range_prodMap, range_id, unitInterval.range_sigmoid]
  have hu : IsOpen (range u) := (Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id
    injective_id isOfType_circle_prod_real.isPlanarAt hX'
    (hf.continuous.comp (continuous_id.prodMap unitInterval.continuous_sigmoid))
    (hf.injective.comp (injective_id.prodMap unitInterval.sigmoid_injective))).isOpen_range
  have hcl : range f = closure (range u) := by
    refine Subset.antisymm ?_ (closure_minimal (range_comp_subset_range _ f) hfc.isClosed_range)
    rw [hur, ← image_univ]
    refine (image_mono fun p _ => ?_).trans (image_closure_subset_closure_image hf.continuous)
    rw [closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
    exact ⟨mem_univ _, p.2.2.1, p.2.2.2⟩
  have h0 : ∀ z, f (z, 0) = (e.symm ∘ κ 0) (z, 0) := fun z => by simp [hκ0, γ]
  have h1 : ∀ z, f (z, 1) = (e.symm ∘ κ 1) (z, 0) := fun z => by simp [hκ0, γ]
  have hlev : ∀ t, f '' {p | p.2 = t} = range fun z => f (z, t) := fun t => by
    ext x
    constructor
    · rintro ⟨⟨z, s⟩, rfl, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, t), rfl, rfl⟩
  rw [hlev, hlev, funext h0, funext h1]
  refine isParallelIn_of_cylinder hfc hu hcl (e.symm.isOpenEmbedding.comp (hκ 0))
    (e.symm.isOpenEmbedding.comp (hκ 1)) ?_ ?_ (ε := 1) (ε' := 1)
    (fun z => by rw [Units.val_one, zpow_one, h0]) (fun z => by rw [Units.val_one, zpow_one, h1])
    isOpen_univ (fun y _ => hX' y) (subset_univ _) (fun _ => mem_univ _) fun _ => mem_univ _
  · rw [range_comp, range_comp]
    exact (disjoint_image_iff e.symm.injective).2 (hκd zero_ne_one)
  · rw [← hcl]
    rintro _ ⟨⟨z, t⟩, rfl⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · exact Or.inr (Or.inl ⟨z, (h0 z).symm⟩)
    rcases eq_or_ne t 1 with rfl | ht1
    · exact Or.inr (Or.inr ⟨z, (h1 z).symm⟩)
    · exact Or.inl (hur.ge ⟨(z, t), ⟨mem_univ _, unitInterval.pos_iff_ne_zero.2 ht0,
        unitInterval.lt_one_iff_ne_one.2 ht1⟩, rfl⟩)

/-- Curves of a closed surface which cobound an annulus and form a bounding pair of genus one, in
the complement of marked points, lie in a surface of genus two. -/
theorem eq_two_of_isGenusOneBoundingPair (hX : IsOfType X g 0 0) (hab : CoboundAnnulus a b)
    {P : Set X} (h : IsGenusOneBoundingPair P a b) : g = 2 :=
  ParallelPairs.genus_eq_two hX (isParallelIn_univ hX hab) h

/-- **Parallel curves as bounding pairs.**  Two curves of a closed surface which cobound an annulus
form a bounding pair of genus one exactly when they do not separate and the surface has genus
two. -/
theorem isGenusOneBoundingPair_iff_of_coboundAnnulus (hX : IsOfType X g 0 0)
    (hab : CoboundAnnulus a b) : IsGenusOneBoundingPair ∅ a b ↔ g = 2 ∧ IsConnected aᶜ :=
  ParallelPairs.isGenusOneBoundingPair_iff hX (isParallelIn_univ hX hab)

end Checks
