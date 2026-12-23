import Canon.CategoryTheory.Presentable.DGCategory.Compact
import Canon.Lemmas.ComplementaryLemmas.StableBridge.TStructures
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryExact
import Canon.Lemmas.InfinityCat.Stable.LeftExactLiftEquivalence
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.StableValue
import Canon.Lemmas.Quasicategory.ExactCube
import Canon.Lemmas.Quasicategory.LeftExactTerminal

/-!
# t-structures on full subcategories

A stable full subcategory of a stable infinity-category whose inclusion is exact has the fibre
sequences of the whole.  If it is closed under truncation, it inherits the t-structure.

## Main definitions and results

* `ComplementaryLemmas.isExact_of_isRightExact`: right exact functors of stable infinity-categories are
  exact.
* `ComplementaryLemmas.restrictedTStructure`: the restricted t-structure.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {X Y : SSet.{u}}

/-- **A right exact functor between stable infinity-categories is exact.** -/
theorem isExact_of_isRightExact (hX : IsStableCategory X) (hY : IsStableCategory Y) {F : X ⟶ Y}
    (hF : SSet.IsRightExact F) : SSet.IsExact F := by
  have := hX.quasicategory
  have := hY.quasicategory
  refine isLeftExact_of_map_pullbackSquares hX F (fun z hz => ?_) fun w hw => ?_
  · obtain ⟨y, hy⟩ := hY.exists_zero
    exact (isZeroVertex_of_isStronglyInitial ⟨y, hy⟩
      (isStronglyInitial_app_of_isRightExact hF (isStronglyInitial_of_isHomInitial hz.1))).2
  · rw [isPullbackSquare_iff_isPushoutSquare_of_stable hY]
    rw [isPullbackSquare_iff_isPushoutSquare_of_stable hX] at hw
    rw [isPushoutSquare_iff_squareSpan] at hw ⊢
    have h := (isRightExact_iff_isColimitCocone F).1 hF _ _ _ hw
    simp only [Category.assoc] at h
    exact h

/-- Exact functors preserve zero objects. -/
theorem isZeroVertex_app (hY : IsStableCategory Y) {F : X ⟶ Y} (hF : SSet.IsExact F) {z : X _⦋0⦌}
    (hz : IsZeroVertex X z) : IsZeroVertex Y (F.app _ z) :=
  InfinityFoundations.isZeroVertex_of_isHomTerminal hY (IsLeftExact.isHomTerminal_app hF hz.2)

/-- **Exact functors preserve fibre sequences.** -/
theorem isFiberSequence_app (hY : IsStableCategory Y) {F : X ⟶ Y} (hF : SSet.IsExact F)
    {a b c : X _⦋0⦌} (h : IsFiberSequence a b c) :
    IsFiberSequence (F.app _ a) (F.app _ b) (F.app _ c) := by
  obtain ⟨q, hq, rfl, rfl, hz, rfl⟩ := h
  exact ⟨q ≫ F, ExactCube.isCartesianCube_comp hF hq, rfl, rfl, isZeroVertex_app hY hF hz, rfl⟩

section Full

variable {R : Set (X _⦋0⦌)} (hX : IsStableCategory X)
  (hR : IsStableCategory (InfinityCat.fullSubcomplex X R : SSet.{u}))
  (hι : SSet.IsRightExact (InfinityCat.fullSubcomplex X R).ι)
  (hiso : ∀ {x y : X _⦋0⦌}, (hoObj x ≅ hoObj y) → x ∈ R → y ∈ R)
include hX hR hι hiso

/-- **The fibre sequences in a stable full subcategory** are those of the whole. -/
theorem isFiberSequence_fullSubcomplex_iff
    {a b c : (InfinityCat.fullSubcomplex X R : SSet.{u}) _⦋0⦌} :
    IsFiberSequence a b c ↔ IsFiberSequence a.1 b.1 c.1 := by
  have := hX.quasicategory
  refine ⟨isFiberSequence_app hX (isExact_of_isRightExact hR hX hι), fun h ↦ ?_⟩
  obtain ⟨F, ⟨h₀₁, hpo⟩, h₀₀, h₁₀, h₁₁⟩ := (isFiberSequence_iff hX).1 h
  have hi := isFullInclusion_infinityCat_fullSubcomplex R
  obtain ⟨v, hv⟩ := hR.exists_zero
  have hv' := isZeroVertex_app hX (isExact_of_isRightExact hR hX hι) hv
  obtain ⟨w, hw⟩ := hi.exists_square_lift (homOfVertex F) fun i j => by
    refine ⟨⟨_, (vertex_mem_fullSubcomplex_iff (squareCorner X F i j)).2 ?_⟩, rfl⟩
    fin_cases i <;> fin_cases j
    · exact h₀₀ ▸ (vertex_mem_fullSubcomplex_iff _).1 a.2
    · exact hiso (nonempty_iso_of_isZeroVertex hv' h₀₁).some
        ((vertex_mem_fullSubcomplex_iff _).1 v.2)
    · exact h₁₀ ▸ (vertex_mem_fullSubcomplex_iff _).1 b.2
    · exact h₁₁ ▸ (vertex_mem_fullSubcomplex_iff _).1 c.2
  have e (i j : Fin 2) : (squareCorner _ (diagramVertex w) i j).1 = squareCorner X F i j := by
    rw [squareCorner, homOfVertex_diagramVertex_eq]
    exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X => φ.app _ (unitSquareVertex i j)) hw
  refine (isFiberSequence_iff hR).2 ⟨diagramVertex w, ⟨hi.isZeroVertex_of_app ?_, ?_⟩,
    Subtype.ext ((e 0 0).trans h₀₀), Subtype.ext ((e 1 0).trans h₁₀),
    Subtype.ext ((e 1 1).trans h₁₁)⟩
  · exact (congrArg (IsZeroVertex X) (e 0 1)).mpr h₀₁
  · rw [homOfVertex_diagramVertex_eq]
    exact hi.isPushoutSquare_of_comp (by rw [hw]; exact hpo)

/-- **A stable full subcategory closed under truncation inherits the t-structure.** -/
def restrictedTStructure (t : X.TStructure)
    (htr : ∀ {n : ℤ} {a x c : X _⦋0⦌}, t.le n a → t.ge (n + 1) c → IsFiberSequence a x c →
      x ∈ R → a ∈ R ∧ c ∈ R) : SSet.TStructure (InfinityCat.fullSubcomplex X R : SSet.{u}) where
  isStable := isStable_of_isStableCategory hR
  le n x := t.le n x.1
  ge n x := t.ge n x.1
  le_of_equiv hz h := t.le_of_equiv (isZeroVertex_app hX (isExact_of_isRightExact hR hX hι) hz)
    ((isFiberSequence_fullSubcomplex_iff hX hR hι hiso).1 h)
  ge_of_equiv hz h := t.ge_of_equiv (isZeroVertex_app hX (isExact_of_isRightExact hR hX hι) hz)
    ((isFiberSequence_fullSubcomplex_iff hX hR hι hiso).1 h)
  le_shift hz h := t.le_shift (isZeroVertex_app hX (isExact_of_isRightExact hR hX hι) hz)
    ((isFiberSequence_fullSubcomplex_iff hX hR hι hiso).1 h)
  ge_shift hz h := t.ge_shift (isZeroVertex_app hX (isExact_of_isRightExact hR hX hι) hz)
    ((isFiberSequence_fullSubcomplex_iff hX hR hι hiso).1 h)
  le_mono := t.le_mono
  ge_mono := t.ge_mono
  orthogonal {n x y} hx hy := by
    have := hX.quasicategory
    have := (isFullInclusion_infinityCat_fullSubcomplex R).isIso_homSpaceCongrHom x y
    exact (trivialFibrations_toUnit_iff_of_iso
      (asIso (homSpaceCongrHom (InfinityCat.fullSubcomplex X R).ι x y))).2 (t.orthogonal hx hy)
  truncation n x := by
    obtain ⟨a, c, ha, hc, h⟩ := t.truncation n x.1
    obtain ⟨ha', hc'⟩ := htr ha hc h ((vertex_mem_fullSubcomplex_iff _).1 x.2)
    exact ⟨⟨a, (vertex_mem_fullSubcomplex_iff _).2 ha'⟩,
      ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc'⟩, ha, hc,
      (isFiberSequence_fullSubcomplex_iff hX hR hι hiso).2 h⟩

end Full

end ComplementaryLemmas
