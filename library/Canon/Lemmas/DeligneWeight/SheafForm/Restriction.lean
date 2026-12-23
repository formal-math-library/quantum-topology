/-
Derived sections over open sets.
-/
import Canon.Lemmas.DeligneWeight.Comparison.OpenSections
import Canon.Lemmas.DeligneWeight.SheafForm.Sections

/-!
# Derived sections over open sets

Let `A` be a complex of presheaves on a space `U`.  The complex `RΓ(W, A)` for an open set `W` is
the quotient of `RΓ(U, A)` by the sections that vanish over `W`, since discontinuous sections can be
extended by zero.

## Main definitions

* `FurtherNotions.DeligneWeight.sectionsOver W hd`: the complex `RΓ(W, A)`.
* `FurtherNotions.DeligneWeight.restrictHom W hd`: the restriction to it.

## Main results

* `FurtherNotions.DeligneWeight.bijectiveBetween_restrictHom`: the restriction is bijective on the
  cohomology above the sections that vanish over `W`.
-/

open ComparisonTheorems.DeligneWeight CategoryTheory Opposite TopologicalSpace Topology

noncomputable section

namespace FurtherNotions.DeligneWeight

section Total

universe u v

variable {K : ℕ → ℕ → Type u} {L : ℕ → ℕ → Type v} [∀ i j, AddCommGroup (K i j)]
  [∀ i j, AddCommGroup (L i j)] {h : ∀ i j, K i j →+ K (i + 1) j} {v : ∀ i j, K i j →+ K i (j + 1)}
  {h' : ∀ i j, L i j →+ L (i + 1) j} {v' : ∀ i j, L i j →+ L i (j + 1)}

/-- Maps that commute with the two differentials of double complexes commute with those of the total
complexes. -/
theorem totalD_map (f : ∀ i j, K i j →+ L i j)
    (hf : ∀ i j x, f (i + 1) j (h i j x) = h' i j (f i j x))
    (hf' : ∀ i j x, f i (j + 1) (v i j x) = v' i j (f i j x)) (x : ∀ i j, K i j) :
    totalD h' v' (fun i j => f i j (x i j)) = fun i j => f i j (totalD h v x i j) := by
  funext i j
  cases i <;> cases j <;> simp [totalD, hf, hf']

end Total

variable {U : TopCat.{0}} {A : ℕ → RationalPresheaf U} {d : ∀ q, A q ⟶ A (q + 1)} {W : Opens U}
  {n : ℤ}

/-- The restriction of the sections over the space to an open subset. -/
def restrictSections (W : Opens U) : SectionsOver A ⊤ →+ SectionsOver A W where
  toFun v b q := (godement (A q) (b + 1)).map (homOfLE le_top).op (v b q)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The restriction commutes with the differentials. -/
theorem sectionsD_restrictSections (v : SectionsOver A ⊤) :
    sectionsD d W (restrictSections W v) = restrictSections W (sectionsD d ⊤ v) := by
  refine totalD_map
    (fun b q => ((godement (A q) (b + 1)).map (homOfLE le_top).op).hom.toAddMonoidHom)
    (fun b q x => ?_) (fun b q x => ?_) v
  · exact (map_smul ((godement (A q) (b + 2)).map (homOfLE le_top).op).hom _ _).trans (congrArg _
      (NatTrans.naturality_apply (godementCoboundary (A q) (b + 1)) (homOfLE le_top).op x).symm)
  · exact (NatTrans.naturality_apply (godementMap (d q) (b + 1)) (homOfLE le_top).op x).symm

variable (A W) in
/-- The sections over `W` of the total degree `n`. -/
def sectionsDegree (n : ℤ) : AddSubgroup (SectionsOver A W) where
  carrier := {v | ∀ b q : ℕ, (b + q : ℤ) ≠ n → v b q = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hv hw b q h := (congrArg₂ (· + ·) (hv b q h) (hw b q h)).trans (add_zero 0)
  neg_mem' hv b q h := (congrArg Neg.neg (hv b q h)).trans neg_zero

theorem sectionsD_mem_sectionsDegree {v : SectionsOver A W} (hv : v ∈ sectionsDegree A W n) :
    sectionsD d W v ∈ sectionsDegree A W (n + 1) := by
  intro b q h
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
  · cases b with
    | zero => rfl
    | succ b => exact (congrArg _ (hv b q fun e => h (by push_cast; omega))).trans (map_zero _)
  · cases q with
    | zero => rfl
    | succ q => exact (congrArg _ (hv b q fun e => h (by push_cast; omega))).trans (map_zero _)

variable (W) (hd : ∀ q, d q ≫ d (q + 1) = 0)

/-- The complex `RΓ(W, A)` of the sections over an open set `W`. -/
abbrev sectionsOver : FilteredComplex :=
  .ofDegree (sectionsD d W) (sectionsDegree A W)
    (totalD_totalD rowD_rowD (columnD_columnD hd) rowD_columnD) sectionsD_mem_sectionsDegree

variable {W} in
/-- The sections of the steps below `0` over an open set `W` are those that vanish over `W`. -/
theorem mem_derivedSections_coarseSteps {m : ℤ} {v : DerivedSections A} :
    v ∈ (derivedSections d hd coarseSteps).P W n m ↔
      v ∈ sectionsDegree A ⊤ n ∧ (m < 0 → restrictSections W v = 0) := by
  refine ⟨fun hv => ⟨fun b q => (hv b q).1, fun hm => funext fun b => funext fun q =>
    funext fun y => ?_⟩, fun hv b q => ⟨hv.1 b q, fun x hx => ?_⟩⟩
  · have h := (hv b q).2 y.1 y.2
    rw [stalkTruncation_coarseSteps_of_neg hm] at h
    exact (germAt_eq_zero_iff.1 h).self_of_nhds
  · obtain hm | hm := lt_or_ge m 0
    · rw [stalkTruncation_coarseSteps_of_neg hm]
      exact germAt_eq_zero_iff.2 (Filter.mem_of_superset (W.isOpen.mem_nhds hx) fun y hy =>
        congrFun (congrFun (congrFun (hv.2 hm) b) q) ⟨y, hy⟩)
    · rw [stalkTruncation_coarseSteps_of_nonneg hm]
      trivial

/-- The **restriction of the derived sections** to an open set. -/
def restrictHom :
    ((derivedSections d hd coarseSteps).sectionComplex W).Hom (sectionsOver W hd) where
  toFun := restrictSections W
  map_d' v := (congrArg _ (sectionsD_top d v).symm).trans (sectionsD_restrictSections v).symm
  map_mem' hv := ⟨fun b q h => (congrArg ((godement (A q) (b + 1)).map (homOfLE le_top).op)
    ((hv b q).1 h)).trans (map_zero _), ((mem_derivedSections_coarseSteps hd).1 hv).2⟩

open Classical in
/-- The complex `RΓ(W, A)` is the quotient of `RΓ(U, A)` by the sections that vanish over `W`. -/
theorem bijectiveBetween_restrictHom : (restrictHom W hd).BijectiveBetween (-1) 0 := by
  refine FilteredComplex.Hom.bijectiveBetween_of_surjective (fun n v hv => ?_) fun n v hv h =>
    (mem_derivedSections_coarseSteps hd).2 ⟨fun b q => (hv b q).1, fun hm => h.2 hm⟩
  refine ⟨fun b q y => if hy : y.1 ∈ W then
    (v b q : ∀ y : W, (godement (A q) b).stalk y.1) ⟨y.1, hy⟩ else 0,
      (mem_derivedSections_coarseSteps hd).2 ⟨fun b q h => funext fun y => ?_,
        fun h => (h.ne rfl).elim⟩, funext fun _ => funext fun _ => funext fun y => dif_pos y.2⟩
  by_cases hy : y.1 ∈ W
  · exact (dif_pos hy).trans (congrFun (hv.1 b q h) ⟨y.1, hy⟩)
  · exact dif_neg hy

end FurtherNotions.DeligneWeight

end
