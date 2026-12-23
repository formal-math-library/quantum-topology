/-
Decompositions of objects along a realisation of fusion rules, the coefficients of a morphism
between decomposed objects, and the comparison of morphisms with equal coefficients in two
realisations.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Canon.Lemmas.FSymbol.Realization

namespace FSymbol

open CategoryTheory MonoidalCategory

universe w v u v' u' uS

section Decomp

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}

/-- A decomposition of the object `Y` as a direct sum of copies of the objects `X s` of a
realisation, `I s` indexing the copies of `X s`: inclusions `ι s i`, projections `π s i`. -/
structure Realization.Decomp (R : Realization k C N) (I : S → Type uS) [∀ s, Fintype (I s)]
    (Y : C) where
  /-- The inclusion of the copy `i` of `X s`. -/
  ι : ∀ s, I s → (R.X s ⟶ Y)
  /-- The projection onto the copy `i` of `X s`. -/
  π : ∀ s, I s → (Y ⟶ R.X s)
  ι_π : ∀ s i, ι s i ≫ π s i = 𝟙 (R.X s)
  ι_π_of_ne : ∀ s i j, i ≠ j → ι s i ≫ π s j = 0
  sum_π_ι : ∑ s, ∑ i, π s i ≫ ι s i = 𝟙 Y

namespace Realization.Decomp

variable {R : Realization k C N} {I J K : S → Type uS} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
  [∀ s, Fintype (K s)] {Y Z W : C}

/-- Inclusions and projections of different copies compose to zero. -/
theorem ι_π_of_sigma_ne (d : R.Decomp I Y) {s t : S} {i : I s} {j : I t}
    (h : (⟨s, i⟩ : Σ s, I s) ≠ ⟨t, j⟩) : d.ι s i ≫ d.π t j = 0 := by
  by_cases hst : s = t
  · subst hst
    exact d.ι_π_of_ne s i j (fun hij => h (by rw [hij]))
  · exact R.hom_eq_zero s t hst _

/-- The coefficient of the identity between two copies. -/
theorem coeff_ι_π (d : R.Decomp I Y) (s : S) (i j : I s) [Decidable (i = j)] :
    R.coeff s (d.ι s i ≫ d.π s j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    rw [d.ι_π, R.coeff_id, if_pos rfl]
  · rw [d.ι_π_of_ne s i j h, R.coeff_zero, if_neg h]

/-- The coefficients of a morphism between decomposed objects: the matrix entry at the copies
`i` and `j` of `X s`. -/
def entry (d : R.Decomp I Y) (e : R.Decomp J Z) (f : Y ⟶ Z) (s : S) (i : I s) (j : J s) : k :=
  R.coeff s (d.ι s i ≫ f ≫ e.π s j)

/-- A morphism between decomposed objects is the sum of its coefficients times the elementary
morphisms. -/
theorem eq_sum_entry (d : R.Decomp I Y) (e : R.Decomp J Z) (f : Y ⟶ Z) :
    f = ∑ s, ∑ i, ∑ j, d.entry e f s i j • d.π s i ≫ e.ι s j := by
  have h1 : f = ∑ t, ∑ j, f ≫ e.π t j ≫ e.ι t j := by
    simp only [← Preadditive.comp_sum]
    rw [e.sum_π_ι, Category.comp_id]
  have h2 : f = ∑ s, ∑ i, d.π s i ≫ d.ι s i ≫ f := by
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    rw [d.sum_π_ι, Category.id_comp]
  have h : f = ∑ s, ∑ i, ∑ t, ∑ j, d.π s i ≫ (d.ι s i ≫ f ≫ e.π t j) ≫ e.ι t j := by
    conv_lhs => rw [h2]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [h1]
    simp only [Preadditive.comp_sum, Category.assoc]
  conv_lhs => rw [h]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [R.eq_coeff_smul s (d.ι s i ≫ f ≫ e.π s j)]
    simp [entry]
  · intro t _ ht
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [R.hom_eq_zero s t (Ne.symm ht) (d.ι s i ≫ f ≫ e.π t j)]
    simp
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Morphisms between decomposed objects with the same coefficients are equal. -/
theorem ext_entry (d : R.Decomp I Y) (e : R.Decomp J Z) {f g : Y ⟶ Z}
    (h : ∀ s i j, d.entry e f s i j = d.entry e g s i j) : f = g := by
  rw [d.eq_sum_entry e f, d.eq_sum_entry e g]
  simp only [h]

/-- The morphism with prescribed coefficients. -/
def ofEntries (d : R.Decomp I Y) (e : R.Decomp J Z) (M : ∀ s, I s → J s → k) : Y ⟶ Z :=
  ∑ s, ∑ i, ∑ j, M s i j • d.π s i ≫ e.ι s j

/-- The coefficients of the morphism with prescribed coefficients. -/
theorem entry_ofEntries (d : R.Decomp I Y) (e : R.Decomp J Z) (M : ∀ s, I s → J s → k)
    (s : S) (i : I s) (j : J s) : d.entry e (d.ofEntries e M) s i j = M s i j := by
  have key : ∀ (t : S) (i' : I t) (j' : J t),
      R.coeff s (d.ι s i ≫ (M t i' j' • d.π t i' ≫ e.ι t j') ≫ e.π s j) =
        M t i' j' * R.coeff s ((d.ι s i ≫ d.π t i') ≫ (e.ι t j' ≫ e.π s j)) := by
    intro t i' j'
    simp [R.coeff_smul]
  simp only [entry, ofEntries, Preadditive.sum_comp, Preadditive.comp_sum, R.coeff_sum, key]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [d.ι_π, e.ι_π, Category.id_comp, R.coeff_id, mul_one]
      · intro j' _ hj
        rw [e.ι_π_of_ne _ _ _ hj, Limits.comp_zero, R.coeff_zero, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [d.ι_π_of_ne _ _ _ (Ne.symm hi), Limits.zero_comp, R.coeff_zero, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro t _ ht
    refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => ?_
    rw [R.hom_eq_zero s t (Ne.symm ht) (d.ι s i ≫ d.π t i'), Limits.zero_comp, R.coeff_zero,
      mul_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- The coefficients of a composite are the matrix product of the coefficients. -/
theorem entry_comp (d : R.Decomp I Y) (e : R.Decomp J Z) (h : R.Decomp K W) (f : Y ⟶ Z)
    (g : Z ⟶ W) (s : S) (i : I s) (l : K s) :
    d.entry h (f ≫ g) s i l = ∑ j, d.entry e f s i j * e.entry h g s j l := by
  have h1 : f ≫ g = ∑ t, ∑ j, (f ≫ e.π t j) ≫ e.ι t j ≫ g := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc (e.π _ _), ← Preadditive.sum_comp]
    rw [e.sum_π_ι, Category.id_comp]
  simp only [entry]
  rw [h1]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, R.coeff_sum]
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← R.coeff_comp]
    simp only [Category.assoc]
  · intro t _ ht
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : d.ι s i ≫ f ≫ e.π t j = 0 := R.hom_eq_zero s t (Ne.symm ht) _
    simp only [Category.assoc]
    rw [reassoc_of% h0, Limits.zero_comp, R.coeff_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- The coefficients are additive. -/
theorem entry_add (d : R.Decomp I Y) (e : R.Decomp J Z) (f g : Y ⟶ Z) (s : S) (i : I s)
    (j : J s) : d.entry e (f + g) s i j = d.entry e f s i j + d.entry e g s i j := by
  simp [entry, R.coeff_add]

/-- The coefficients are homogeneous. -/
theorem entry_smul (d : R.Decomp I Y) (e : R.Decomp J Z) (c : k) (f : Y ⟶ Z) (s : S)
    (i : I s) (j : J s) : d.entry e (c • f) s i j = c * d.entry e f s i j := by
  simp [entry, R.coeff_smul]

end Realization.Decomp

end Decomp

section Rel

variable {k : Type w} [CommRing k] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  {R : Realization k C N} {R' : Realization k C' N}
  {I J K : S → Type uS} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] [∀ s, Fintype (K s)]
  {Y Z W : C} {Y' Z' W' : C'}

namespace Realization.Decomp

/-- Two morphisms between decomposed objects, in two realisations of the same fusion rules
and with the same index families, correspond when they have the same coefficients. -/
def Rel (d : R.Decomp I Y) (e : R.Decomp J Z) (d' : R'.Decomp I Y') (e' : R'.Decomp J Z')
    (f : Y ⟶ Z) (f' : Y' ⟶ Z') : Prop :=
  ∀ s i j, d.entry e f s i j = d'.entry e' f' s i j

/-- The morphism of the second realisation with the coefficients of a morphism of the
first. -/
def transfer (d : R.Decomp I Y) (e : R.Decomp J Z) (d' : R'.Decomp I Y') (e' : R'.Decomp J Z')
    (f : Y ⟶ Z) : Y' ⟶ Z' :=
  d'.ofEntries e' (d.entry e f)

variable {d : R.Decomp I Y} {e : R.Decomp J Z} {h : R.Decomp K W}
  {d' : R'.Decomp I Y'} {e' : R'.Decomp J Z'} {h' : R'.Decomp K W'}

/-- A morphism corresponds to its transfer. -/
theorem rel_transfer (d : R.Decomp I Y) (e : R.Decomp J Z) (d' : R'.Decomp I Y')
    (e' : R'.Decomp J Z') (f : Y ⟶ Z) : Rel d e d' e' f (transfer d e d' e' f) :=
  fun s i j => (d'.entry_ofEntries e' _ s i j).symm

/-- The correspondence is symmetric in the two realisations. -/
theorem Rel.symm {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (hf : Rel d e d' e' f f') : Rel d' e' d e f' f :=
  fun s i j => (hf s i j).symm

/-- A morphism has at most one correspondent. -/
theorem Rel.unique {f : Y ⟶ Z} {f' f'' : Y' ⟶ Z'} (hf : Rel d e d' e' f f')
    (hf' : Rel d e d' e' f f'') : f' = f'' :=
  d'.ext_entry e' fun s i j => (hf s i j).symm.trans (hf' s i j)

/-- The correspondent of a morphism is its transfer. -/
theorem Rel.eq_transfer {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (hf : Rel d e d' e' f f') :
    f' = transfer d e d' e' f :=
  hf.unique (rel_transfer d e d' e' f)

/-- Composites of corresponding morphisms correspond. -/
theorem Rel.comp {f : Y ⟶ Z} {f' : Y' ⟶ Z'} {g : Z ⟶ W} {g' : Z' ⟶ W'}
    (hf : Rel d e d' e' f f') (hg : Rel e h e' h' g g') : Rel d h d' h' (f ≫ g) (f' ≫ g') := by
  intro s i l
  rw [d.entry_comp e h, d'.entry_comp e' h']
  exact Finset.sum_congr rfl fun j _ => by rw [hf s i j, hg s j l]

/-- The identities of objects with corresponding decompositions correspond. -/
theorem Rel.id (d : R.Decomp I Y) (d' : R'.Decomp I Y') : Rel d d d' d' (𝟙 Y) (𝟙 Y') := by
  classical
  intro s i j
  simp only [entry, Category.id_comp]
  rw [d.coeff_ι_π, d'.coeff_ι_π]

/-- Sums of corresponding morphisms correspond. -/
theorem Rel.add {f g : Y ⟶ Z} {f' g' : Y' ⟶ Z'} (hf : Rel d e d' e' f f')
    (hg : Rel d e d' e' g g') : Rel d e d' e' (f + g) (f' + g') := by
  intro s i j
  rw [entry_add, entry_add, hf s i j, hg s i j]

/-- Multiples of corresponding morphisms correspond. -/
theorem Rel.smul (c : k) {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (hf : Rel d e d' e' f f') :
    Rel d e d' e' (c • f) (c • f') := by
  intro s i j
  rw [entry_smul, entry_smul, hf s i j]

end Realization.Decomp

end Rel

end FSymbol
