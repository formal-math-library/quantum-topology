/-
The steps of a book are attached along half spaces.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Book
import Canon.Lemmas.DefectTQFT.Polyhedral.ConeSides
import Canon.Lemmas.OrientedStratified.ProductFiltration

/-!
# Sides of books

Books are kept by open embeddings and by products with a line.  The steps of a book are attached to
the earlier steps along half spaces, unless the book has a stratum of codimension two without pages.

## Main definition

* `CutOpen.HasPagesAt n F x`: a stratum of codimension two at `x` has pages.

## Main results

* `CutOpen.IsBookAt.map`, `CutOpen.IsBookAt.prodLine`, `CutOpen.IsBookAt.prodHalf`
* `CutOpen.IsBookAt.isSidedAt`: books with pages have sides.
-/

open Set Filter Topology OrientedStratified OrientedStratified.Stratification

noncomputable section

namespace CutOpen

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {E : Set X} {F : ℕ → Set X}
  {G : ℕ → Set Y} {x : X}

/-- If `x` lies in a stratum of codimension two, then it lies in the closure of those of codimension
one. -/
def HasPagesAt (n : ℕ) (F : ℕ → Set X) (x : X) : Prop :=
  ∀ i, i + 2 = n → x ∈ F i → x ∈ closure (stratumOf F (i + 1))

theorem HasPagesAt.comap {f : X → Y} (h : HasPagesAt n G (f x)) (hf : IsOpenEmbedding f)
    (hG : ∀ j x, f x ∈ G j ↔ x ∈ F j) : HasPagesAt n F x := fun i hi hx => by
  have hs : f ⁻¹' stratumOf G (i + 1) = stratumOf F (i + 1) :=
    Set.ext fun x => mem_stratumOf_congr (fun j => hG j x) _
  rw [← hs, ← hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous]
  exact h i hi ((hG i x).2 hx)

theorem HasPagesAt.of_prod {K : Set ℝ} {t : K} (h : HasPagesAt (n + 1) (prodSkeleton F K) (x, t)) :
    HasPagesAt n F x := fun i hi hx =>
  map_mem_closure continuous_fst (h (i + 1) (by omega) hx)
    fun _ hp => mem_stratumOf_prodSkeleton.1 hp

theorem eucProdHomeomorph_zero (n : ℕ) : eucProdHomeomorph n 0 = (0, ⟨0, trivial⟩) := rfl

/-- The step `n` of a book of dimension `n` is everything. -/
theorem IsBook.mem_top {G : ℕ → Set (Euc n)} (hG : IsBook G) (y : Euc n) : y ∈ G n := by
  induction hG with
  | point => trivial
  | line _ ih => exact ih _
  | wall => exact fun _ => trivial
  | pages hP => exact fun _ h => (one_ne_zero h).elim

theorem IsBookAt.mem_top (h : IsBookAt E F n x) : x ∈ F n := by
  cases h with
  | inner hG hf hE hF => exact (hF _ _).2 (hG.mem_top 0)
  | outer hG hf hE hF => exact (hF _ _).2 (hG.mem_top 0)

/-- The steps of a book with pages are attached along half spaces. -/
theorem IsBook.isSidedAt {G : ℕ → Set (Euc n)} (hG : IsBook G) (h : HasPagesAt n G 0) :
    IsSidedAt ∅ G 0 := by
  induction hG with
  | point =>
    refine ⟨False.elim, fun i hi hb => ?_, fun i hi _ => hasSidesAt_of_subset subset_rfl _⟩
    cases i with
    | zero => exact ⟨_, (Homeomorph.Set.univ _).symm.isOpenEmbedding, ⟨0, rfl⟩,
        fun v h => h.elim id fun ⟨j, hj, _⟩ => Nat.not_lt_zero j hj⟩
    | succ i => exact (hb (Or.inr ⟨0, i.succ_pos, trivial⟩)).elim
  | @line n G hG ih =>
    have he := (eucProdHomeomorph n).symm.isOpenEmbedding
    have h0 : (eucProdHomeomorph n).symm (0, ⟨0, trivial⟩) = 0 :=
      ((eucProdHomeomorph n).symm_apply_eq).2 (eucProdHomeomorph_zero n).symm
    have hF (j : ℕ) (p : Euc n × (univ : Set ℝ)) : (eucProdHomeomorph n).symm p ∈
        eucProdHomeomorph n ⁻¹' prodSkeleton G univ j ↔ p ∈ prodSkeleton G univ j := by
      rw [mem_preimage, Homeomorph.apply_symm_apply]
    rw [← h0] at h ⊢
    exact ((ih (h.comap he hF).of_prod).prodLine _).map he (fun _ => Iff.rfl) hF
  | wall => exact isSidedAt_cone_zero fun _ => rfl
  | pages hP =>
    refine isSidedAt_cone_one (hP.subset fun p hp => hp rfl) ?_ fun i =>
      eq_univ_of_forall fun p h => (i.succ_ne_zero h).elim
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, h 0 rfl rfl⟩
    exact ⟨_, (mem_stratumOf_coneSkeleton.1 hy).2.1⟩

/-- The same for spaces that look like books. -/
theorem IsBookAt.isSidedAt (h : IsBookAt E F n x) (hx : HasPagesAt n F x) : IsSidedAt E F x := by
  cases h with
  | inner hG hf hE hF =>
    exact (hG.isSidedAt (hx.comap hf hF)).map hf (fun y => iff_of_false (hE y) id) hF
  | outer hG hf hE hF => exact ((hG.isSidedAt (hx.comap hf hF).of_prod).prodHalf _).map hf hE hF

/-- Books at `x` under open embeddings. -/
theorem IsBookAt.map (h : IsBookAt E F n x) {f : X → Y} (hf : IsOpenEmbedding f) {E' : Set Y}
    (hE : ∀ x, f x ∈ E' ↔ x ∈ E) (hG : ∀ j x, f x ∈ G j ↔ x ∈ F j) : IsBookAt E' G n (f x) := by
  cases h with
  | inner hB hg hE' hF =>
    exact .inner hB (hf.comp hg) (fun y => (hE _).not.2 (hE' y)) fun i y => (hG i _).trans (hF i y)
  | outer hB hg hE' hF =>
    exact .outer hB (hf.comp hg) (fun y => (hE _).trans (hE' y)) fun i y => (hG i _).trans (hF i y)

/-- The product of a book with a line. -/
theorem IsBookAt.prodLine (h : IsBookAt ∅ F n x) (t : (univ : Set ℝ)) :
    IsBookAt ∅ (prodSkeleton F univ) (n + 1) (x, t) := by
  cases h with
  | @inner n G hB f hf hE hF =>
    let g : ↥(univ : Set ℝ) ≃ₜ ↥(univ : Set ℝ) := (Homeomorph.Set.univ ℝ).trans
      ((Homeomorph.addRight t.1).trans (Homeomorph.Set.univ ℝ).symm)
    have h := IsBookAt.inner (E := ∅) (F := prodSkeleton F univ) hB.line
      ((hf.prodMap g.isOpenEmbedding).comp (eucProdHomeomorph n).isOpenEmbedding) (fun _ => id)
      fun i y => by
        cases i with
        | zero => exact Iff.rfl
        | succ i => exact hF i _
    rwa [Function.comp_apply, eucProdHomeomorph_zero, Prod.map_apply, show g ⟨0, trivial⟩ = t from
      Subtype.ext (zero_add _)] at h
  | outer hB hf hE hF => exact ((hE (0, ⟨0, self_mem_Ici⟩)).2 rfl).elim

/-- The product of a book with the half line. -/
theorem IsBookAt.prodHalf (h : IsBookAt ∅ F n x) :
    IsBookAt (bottom X) (prodSkeleton F (Ici 0)) (n + 1) (x, ⟨0, self_mem_Ici⟩) := by
  cases h with
  | @inner n G hB f hf hE hF =>
    exact .outer hB (f := Prod.map f id) (hf.prodMap .id) (fun _ => Iff.rfl) fun i y => by
      cases i with
      | zero => exact Iff.rfl
      | succ i => exact hF i _
  | outer hB hf hE hF => exact ((hE (0, ⟨0, self_mem_Ici⟩)).2 rfl).elim

end CutOpen
