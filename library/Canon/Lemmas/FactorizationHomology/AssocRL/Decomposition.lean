/-
Families of disc-like open subsets of an interval as unions of their components.
-/
import Canon.Lemmas.FactorizationHomology.IntervalComponents

/-!
# Decompositions of families of disc-like open subsets

Let `J` be a set of real numbers.  Every family of disc-like open subsets of `J` is the union of a
family of basic intervals, its components.  Such a decomposition is unique up to the numbering, and
every morphism from a family of basic intervals factors uniquely through it.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.IsDecomposition`
* `ComparisonTheorems.IntervalAlgebra.IsDecomposition.existsUnique`
* `ComparisonTheorems.IntervalAlgebra.exists_isDecomposition`
-/

universe u

open CategoryTheory Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp

namespace ComparisonTheorems.IntervalAlgebra

variable {J : Set ℝ} {R X Y : Fam.{u} J}

/-- A morphism from a family of basic intervals to a family of disc-like open subsets *decomposes*
the latter if every member is the union of the intervals over it and every interval lies over a
member. -/
structure IsDecomposition (ε : R ⟶ X) : Prop where
  isBasic : ∀ a, IsBasic J (R.mem a)
  ne_none : ∀ a, ε.down.1 a ≠ none
  exists_mem : ∀ i, ∀ x ∈ X.mem i, ∃ a, ε.down.1 a = some i ∧ x ∈ R.mem a

/-- A basic interval in a member that is the union of the sets over it lies in one of them. -/
theorem exists_subset_mem {ε : R ⟶ X} {i : Fin X.card}
    (hε : ∀ x ∈ X.mem i, ∃ a, ε.down.1 a = some i ∧ x ∈ R.mem a) {I : Set ℝ}
    (hI : IsBasic J I) (h : I ⊆ X.mem i) : ∃ a, ε.down.1 a = some i ∧ I ⊆ R.mem a := by
  obtain ⟨-, ⟨x, hx⟩, hc, -⟩ := hI
  obtain ⟨a, ha, hxa⟩ := hε x (h hx)
  refine ⟨a, ha, R.subset_mem_of_isPreconnected ε.down.1 ε.down.2.1 ha hc.isPreconnected
    (fun y hy => ?_) hx hxa⟩
  obtain ⟨b, hb, hyb⟩ := hε y (h hy)
  exact mem_iUnion₂.2 ⟨b, hb, hyb⟩

namespace IsDecomposition

variable {ε : R ⟶ X}

/-- The set over a member that contains a given non-empty one is unique. -/
theorem eq_of_subset {I : Set ℝ} (hI : I.Nonempty) {i : Fin X.card} {a b : Fin R.card}
    (ha : ε.down.1 a = some i) (hb : ε.down.1 b = some i) (h : I ⊆ R.mem a) (h' : I ⊆ R.mem b) :
    a = b := by
  obtain ⟨x, hx⟩ := hI
  by_contra hne
  exact Set.disjoint_left.1 (ε.down.2.1 a b i ha hb hne) (h hx) (h' hx)

/-- Every morphism from a family of basic intervals factors uniquely through a decomposition. -/
theorem existsUnique (hε : IsDecomposition ε) (hY : ∀ y, IsBasic J (Y.mem y)) (f : Y ⟶ X) :
    ∃! g : Y ⟶ R, g ≫ ε = f := by
  classical
  let P : Fin Y.card → Fin R.card → Prop := fun y a =>
    f.down.1 y = ε.down.1 a ∧ Y.mem y ⊆ R.mem a
  have hP : ∀ {y a b}, P y a → P y b → a = b := fun {y a b} ha hb => by
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hε.ne_none a)
    exact eq_of_subset (hY y).2.1 hi (hb.1.symm.trans (ha.1.trans hi)) ha.2 hb.2
  have hP' : ∀ y i, f.down.1 y = some i → ∃ a, P y a := fun y i hi => by
    obtain ⟨a, ha, h⟩ := exists_subset_mem (hε.exists_mem i) (hY y) (f.down.2.2 y i hi)
    exact ⟨a, hi.trans ha.symm, h⟩
  let γ : Fin Y.card → Option (Fin R.card) := fun y =>
    if h : ∃ a, P y a then some h.choose else none
  have hγ : ∀ y a, γ y = some a ↔ P y a := fun y a => by
    by_cases h : ∃ a, P y a
    · rw [show γ y = some h.choose from dif_pos h, Option.some_inj]
      exact ⟨fun h' => h' ▸ h.choose_spec, hP h.choose_spec⟩
    · rw [show γ y = none from dif_neg h]
      exact iff_of_false (Option.some_ne_none a).symm fun h' => h ⟨a, h'⟩
  have hfac : ∀ (γ' : Fin Y.card → Option (Fin R.card)) (y), (∀ a, γ' y = some a → P y a) →
      (∀ a, P y a → γ' y = some a) → (γ' y).bind ε.down.1 = f.down.1 y := fun γ' y h h' => by
    refine Option.ext fun i => Option.bind_eq_some_iff.trans
      ⟨fun ⟨a, ha, hi⟩ => (h a ha).1.trans hi, fun hi => ?_⟩
    obtain ⟨a, ha⟩ := hP' y i hi
    exact ⟨a, h' a ha, ha.1.symm.trans hi⟩
  refine ⟨Fam.homMk γ ⟨fun y y' a hy hy' hne => ?_, fun y a hy => ((hγ y a).1 hy).2⟩,
    Fam.hom_ext (funext fun y => hfac γ y (fun a => (hγ y a).1) fun a => (hγ y a).2),
    fun g hg => Fam.hom_ext (funext fun y => Option.ext fun a => ?_)⟩
  · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hε.ne_none a)
    exact f.down.2.1 y y' i (((hγ y a).1 hy).1.trans hi) (((hγ y' a).1 hy').1.trans hi) hne
  · have hgP : ∀ b, g.down.1 y = some b → P y b := fun b hb =>
      ⟨(congrFun (congrArg (fun k : Y ⟶ X => k.down.1) hg) y).symm.trans
        ((congrArg (Option.bind · ε.down.1) hb).trans rfl), g.down.2.2 y b hb⟩
    refine Iff.trans ⟨hgP a, fun ha => ?_⟩ (hγ y a).symm
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hε.ne_none a)
    have h : (g.down.1 y).bind ε.down.1 = some i :=
      (congrFun (congrArg (fun k : Y ⟶ X => k.down.1) hg) y).trans (ha.1.trans hi)
    obtain ⟨b, hb, -⟩ := Option.bind_eq_some_iff.1 h
    rw [hb, hP (hgP b hb) ha]

/-- Two decompositions are the same up to the numbering of the intervals. -/
theorem exists_iso {R' : Fam.{u} J} {ε' : R' ⟶ X} (hε : IsDecomposition ε)
    (hε' : IsDecomposition ε') : ∃ u : R ≅ R', u.hom ≫ ε' = ε := by
  obtain ⟨u, hu, -⟩ := hε'.existsUnique hε.isBasic ε
  obtain ⟨v, hv, -⟩ := hε.existsUnique hε'.isBasic ε'
  refine ⟨⟨u, v, (hε.existsUnique hε.isBasic ε).unique ?_ (Category.id_comp ε),
    (hε'.existsUnique hε'.isBasic ε').unique ?_ (Category.id_comp ε')⟩, hu⟩
  · rw [Category.assoc, hv, hu]
  · rw [Category.assoc, hu, hv]

end IsDecomposition

/-- A family of disc-like open subsets is decomposed by the family of the components of its
members. -/
theorem exists_isDecomposition (X : Fam.{u} J) :
    ∃ (R : Fam.{u} J) (ε : R ⟶ X), IsDecomposition ε := by
  choose k I hI hd hU using fun i => (X.down.2 i).2
  let e := finSigmaFinEquiv (n := k)
  let R : Fam.{u} J := Fam.of fun a => ⟨I (e.symm a).1 (e.symm a).2, (hI _ _).isDiscLike⟩
  have hR : ∀ p, R.mem (e p) = I p.1 p.2 := fun p =>
    congrArg (fun p : Σ i, Fin (k i) => I p.1 p.2) (e.symm_apply_apply p)
  have hsub : ∀ i c, I i c ⊆ X.mem i := fun i c => (subset_iUnion (I i) c).trans (hU i).superset
  refine ⟨R, Fam.homMk (fun a => some (e.symm a).1) ⟨fun a b i ha hb hne => ?_, fun a i ha => ?_⟩,
    fun a => hI _ _, fun a => Option.some_ne_none _, fun i x hx => ?_⟩
  · obtain ⟨⟨i', c⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨i'', d⟩, rfl⟩ := e.surjective b
    simp only [Equiv.symm_apply_apply, Option.some_inj] at ha hb
    subst ha hb
    rw [hR, hR]
    exact hd _ fun h => hne (congrArg e (congrArg (Sigma.mk _) h))
  · obtain rfl := Option.some_inj.1 ha
    exact hsub _ _
  · obtain ⟨c, hc⟩ := mem_iUnion.1 ((hU i).subset hx)
    exact ⟨e ⟨i, c⟩, congrArg (some ·.1) (e.symm_apply_apply _), (hR ⟨i, c⟩).superset hc⟩

end ComparisonTheorems.IntervalAlgebra
