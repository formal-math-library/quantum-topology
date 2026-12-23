import Canon.CategoryTheory.Enriched.ChainComplexDG

/-!
# Morphisms of chain complexes of any degree, in components

A morphism of degree `p` between chain complexes is a family of morphisms `M_i ⟶ N_{i + p}`, with
the usual differential and composition.

## Main results

* `CategoryTheory.EnrichedDGCategory.exists_components_chainComplexDG`
-/

universe v u

namespace CategoryTheory.EnrichedDGCategory

open CochainComplex.HomComplex

variable {A : Type u} [Category.{v} A] [Preadditive A] {L M N : ChainComplex A ℤ} {p q n : ℤ}

/-- A map between the terms of doubly negated index, as one between the terms themselves. -/
noncomputable def ofNegNeg {i j : ℤ} (f : M.X (- -i) ⟶ N.X (- -j)) : M.X i ⟶ N.X j :=
  (M.XIsoOfEq (neg_neg i).symm).hom ≫ f ≫ (N.XIsoOfEq (neg_neg j)).hom

/-- The component `M_i ⟶ N_j` of a morphism of degree `p` of chain complexes, for `j = i + p`. -/
noncomputable def chainComponent (f : ((chainComplexDG A).hom M N).X p) (i j : ℤ) (h : i + p = j) :
    M.X i ⟶ N.X j :=
  ofNegNeg (Cochain.v (F := reindexUp A M) (G := reindexUp A N) (n := -p) f (-i) (-j) (by omega))

/-- Morphisms of degree `p` are the families of morphisms `M_i ⟶ N_{i + p}`. -/
theorem bijective_chainComponent :
    Function.Bijective (chainComponent (M := M) (N := N) (p := p)) := by
  constructor
  · intro f f' h
    refine Cochain.ext (F := reindexUp A M) (G := reindexUp A N) f f' fun a b hab => ?_
    obtain ⟨i, rfl⟩ : ∃ i, a = -i := ⟨-a, (neg_neg a).symm⟩
    obtain ⟨j, rfl⟩ : ∃ j, b = -j := ⟨-b, (neg_neg b).symm⟩
    have e (x y : M.X (- -i) ⟶ N.X (- -j)) (h : ofNegNeg x = ofNegNeg y) : x = y := by
      simpa [ofNegNeg] using h
    exact e _ _ (congrFun (congrFun (congrFun h i) j) (by omega))
  · intro g
    refine ⟨Cochain.mk (F := reindexUp A M) (G := reindexUp A N) fun a b hab =>
      show M.X (-a) ⟶ N.X (-b) from g (-a) (-b) (by omega), ?_⟩
    funext i j h
    have e : ∀ (i' j' : ℤ) (hi : i' = i) (hj : j' = j),
        (M.XIsoOfEq hi.symm).hom ≫ g i' j' (by omega) ≫ (N.XIsoOfEq hj).hom = g i j h := by
      rintro _ _ rfl rfl
      simp
    exact (congrArg ofNegNeg (Cochain.mk_v _ _ _ _)).trans (e _ _ (neg_neg i) (neg_neg j))

/-- The components of a differential. -/
theorem chainComponent_d (f : ((chainComplexDG A).hom M N).X p) (i j : ℤ) (h : i + (p - 1) = j) :
    chainComponent ((((chainComplexDG A).hom M N).d p (p - 1)).hom f) i j h =
      chainComponent f i (j + 1) (by omega) ≫ N.d (j + 1) j -
        p.negOnePow • M.d i (i - 1) ≫ chainComponent f (i - 1) j (by omega) := by
  have hsign : (-(p - 1)).negOnePow = -p.negOnePow := by
    rw [Int.negOnePow_neg, Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]
  have e (a : M.X (- -i) ⟶ N.X (- -(j + 1))) (b : M.X (- -(i - 1)) ⟶ N.X (- -j)) :
      ofNegNeg (a ≫ N.d (- -(j + 1)) (- -j) + (-(p - 1)).negOnePow • M.d (- -i) (- -(i - 1)) ≫ b) =
        ofNegNeg a ≫ N.d (j + 1) j - p.negOnePow • M.d i (i - 1) ≫ ofNegNeg b := by
    rw [hsign]
    simp [ofNegNeg, sub_eq_add_neg]
  exact (congrArg ofNegNeg (δ_v (-p) (-(p - 1)) (by omega)
    (f : Cochain (reindexUp A M) (reindexUp A N) (-p)) (-i) (-j) (by omega) (-(j + 1)) (-(i - 1))
      (by omega) (by omega))).trans (e _ _)

/-- The components of a composite. -/
theorem chainComponent_comp (h : p + q = n) (g : ((chainComplexDG A).hom M N).X p)
    (f : ((chainComplexDG A).hom L M).X q) (i j k : ℤ) (hij : i + q = j) (hjk : j + p = k) :
    chainComponent ((chainComplexDG A).comp p q n h g f) i k (by omega) =
      chainComponent f i j hij ≫ chainComponent g j k hjk := by
  have e (a : L.X (- -i) ⟶ M.X (- -j)) (b : M.X (- -j) ⟶ N.X (- -k)) :
      ofNegNeg (a ≫ b) = ofNegNeg a ≫ ofNegNeg b := by simp [ofNegNeg]
  exact (congrArg ofNegNeg (Cochain.comp_v (F := reindexUp A L) (G := reindexUp A M)
    (K := reindexUp A N) f g (by omega : -q + -p = -n) (-i) (-j) (-k) (by omega) (by omega))).trans
      (e _ _)

variable (A) in
/-- **The differential graded category of chain complexes.** A morphism of degree `p` from `M` to
`N` is a family `c f` of morphisms `M_i ⟶ N_j`, one for each `i` with `j = i + p`; morphisms are
added and composed in components, and `d f = d ∘ f - (-1) ^ p • (f ∘ d)`. -/
theorem exists_components_chainComplexDG :
    ∃ c : ∀ {M N : ChainComplex A ℤ} {p : ℤ}, ((chainComplexDG A).hom M N).X p →
        ∀ i j : ℤ, i + p = j → (M.X i ⟶ N.X j),
      (∀ (M N : ChainComplex A ℤ) (p : ℤ), Function.Bijective (c (M := M) (N := N) (p := p))) ∧
      (∀ {M N : ChainComplex A ℤ} {p : ℤ} (f f' : ((chainComplexDG A).hom M N).X p) (i j : ℤ)
        (h : i + p = j), c (f + f') i j h = c f i j h + c f' i j h) ∧
      (∀ {M N : ChainComplex A ℤ} {p : ℤ} (f : ((chainComplexDG A).hom M N).X p) (i j : ℤ)
        (h : i + (p - 1) = j), c ((((chainComplexDG A).hom M N).d p (p - 1)).hom f) i j h =
          c f i (j + 1) (by omega) ≫ N.d (j + 1) j -
            p.negOnePow • M.d i (i - 1) ≫ c f (i - 1) j (by omega)) ∧
      (∀ {L M N : ChainComplex A ℤ} {p q n : ℤ} (h : p + q = n)
        (g : ((chainComplexDG A).hom M N).X p) (f : ((chainComplexDG A).hom L M).X q) (i j k : ℤ)
        (hij : i + q = j) (hjk : j + p = k),
          c ((chainComplexDG A).comp p q n h g f) i k (by omega) = c f i j hij ≫ c g j k hjk) ∧
      ∀ (M : ChainComplex A ℤ) (i : ℤ),
        c ((chainComplexDG A).id M) i i (add_zero i) = 𝟙 (M.X i) := by
  refine ⟨chainComponent, fun _ _ _ => bijective_chainComponent, fun {M N _} f f' i j h => ?_,
    chainComponent_d, chainComponent_comp, fun M i => ?_⟩
  · have e (x y : M.X (- -i) ⟶ N.X (- -j)) : ofNegNeg (x + y) = ofNegNeg x + ofNegNeg y := by
      simp [ofNegNeg]
    exact e _ _
  · have h : ofNegNeg (𝟙 (M.X (- -i))) = 𝟙 (M.X i) := by simp [ofNegNeg]
    exact (congrArg ofNegNeg (Cochain.ofHom_v (𝟙 (reindexUp A M)) (-i))).trans h

end CategoryTheory.EnrichedDGCategory
