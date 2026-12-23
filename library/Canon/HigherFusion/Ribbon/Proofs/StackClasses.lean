import Canon.HigherFusion.Ribbon.Proofs.StackFrames
import Canon.HigherFusion.Ribbon.Proofs.TensorClasses

/-!
# The product of stacking of words at vertices

At a vertex of the level `2` of the second direction slide the three faces from their standard
frames to a frame cut at the middle interval and its halves.  This compares the juxtaposition of
the words of the short faces with the word of the long one; the comparison does not depend on the
frame or the straightenings, and it commutes with the classes between all places.

## Main definitions

* `HigherFusion.Ribbon.IsStackAt`: comparisons read in every cut frame.
* `HigherFusion.Ribbon.columnStack`: the product of stacking at vertices.

## Main results

* `HigherFusion.Ribbon.existsUnique_isStackAt`.
* `HigherFusion.Ribbon.columnStack_at`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

/-- The word of stacked straightenings. -/
theorem wordObj_stack {a b : ℕ} {P : PointConfig a} {Q : PointConfig b} (S : Straightening P)
    (T : Straightening Q) : wordObj (S.stack T) = wordObj S ⊗ wordObj T :=
  S.word_stack T

/-- A comparison of the words of the faces that is read in every cut frame: followed by the
slide of the long face it is the tensor product of those of the short ones. -/
def IsStackAt (x : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ ⦋0⦌) 0)
    (ψ : endWord (stackFace 2 x) ⊗ endWord (stackFace 0 x) ⟶ endWord (stackFace 1 x)) : Prop :=
  ∀ (c V : ExtSimplex 0 → ℝ) (h : IsSplitAt (x.I 1) c V) {a b : ℕ} {P : PointConfig a}
    {Q : PointConfig b} (S : Straightening P) (T : Straightening Q)
    (f₂ : endWord (stackFace 2 x) ⟶ wordObj S) (f₀ : endWord (stackFace 0 x) ⟶ wordObj T)
    (f₁ : endWord (stackFace 1 x) ⟶ wordObj (S.stack T)),
    StandardSlide (stackFace 2 x) h.lowerHalf S f₂ →
    StandardSlide (stackFace 0 x) h.upperHalf T f₀ →
    StandardSlide (stackFace 1 x) h.longRow (S.stack T) f₁ →
    f₂ ⊗ₘ f₀ = ψ ≫ f₁ ≫ eqToHom (wordObj_stack S T)

/-- **There is one comparison of the words read in every cut frame**, an isomorphism. -/
theorem existsUnique_isStackAt (x : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ ⦋0⦌) 0) :
    ∃ ψ : endWord (stackFace 2 x) ⊗ endWord (stackFace 0 x) ≅ endWord (stackFace 1 x),
      IsStackAt x ψ.hom ∧ ∀ ψ', IsStackAt x ψ' → ψ' = ψ.hom := by
  have h := isSplitAt_middle (x.I 1)
  obtain ⟨a, P, S, hP⟩ := exists_straightened (stackFace 2 x) h.lowerHalf
  obtain ⟨b, Q, T, hQ⟩ := exists_straightened (stackFace 0 x) h.upperHalf
  have hR := h.hasFrameConfig_stack hP hQ
  obtain ⟨φ₂, hφ₂⟩ := exists_standardSlide _ hP S
  obtain ⟨φ₀, hφ₀⟩ := exists_standardSlide _ hQ T
  obtain ⟨φ₁, hφ₁⟩ := exists_standardSlide _ hR (S.stack T)
  let ψ := (φ₂ ⊗ᵢ φ₀) ≪≫ (φ₁ ≪≫ eqToIso (wordObj_stack S T)).symm
  have hψ : φ₂.hom ⊗ₘ φ₀.hom = ψ.hom ≫ φ₁.hom ≫ eqToHom (wordObj_stack S T) := by
    simp [ψ]
  refine ⟨ψ, fun c' V' h' {a' b' P' Q'} S' T' f₂ f₀ f₁ hf₂ hf₀ hf₁ => ?_, fun ψ' hψ' => ?_⟩
  · obtain ⟨d₂, hd₂⟩ := hP.exists_wordSlide (SlidesFrame.hasConfig hf₂).2 S S'
    obtain ⟨d₀, hd₀⟩ := hQ.exists_wordSlide (SlidesFrame.hasConfig hf₀).2 T T'
    obtain ⟨d₁, hd₁⟩ := hR.exists_wordSlide (SlidesFrame.hasConfig hf₁).2
      (S.stack T) (S'.stack T')
    have e₂ : φ₂.hom ≫ d₂ = f₂ := (SlidesFrame.comp hφ₂ hd₂).unique hf₂
    have e₀ : φ₀.hom ≫ d₀ = f₀ := (SlidesFrame.comp hφ₀ hd₀).unique hf₀
    have e₁ : φ₁.hom ≫ d₁ = f₁ := (SlidesFrame.comp hφ₁ hd₁).unique hf₁
    have ht := comp_eqToHom_of_heq_tensor (X := wordObj _) (X' := wordObj _)
      (h.heq_tensor_stackSlide h' hd₁ hd₂ hd₀) (wordObj_stack S T) (wordObj_stack S' T')
    rw [← e₂, ← e₀, ← e₁, ← tensorHom_comp_tensorHom, hψ]
    simp only [Category.assoc]
    rw [← ht]
  · have := hψ' _ _ h S T _ _ _ hφ₂ hφ₀ hφ₁
    rw [hψ] at this
    exact ((cancel_mono (φ₁.hom ≫ eqToHom (wordObj_stack S T))).1 this).symm

/-- The comparison of the words at a vertex. -/
def stackComparison (x : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ ⦋0⦌) 0) :
    endWord (stackFace 2 x) ⊗ endWord (stackFace 0 x) ≅ endWord (stackFace 1 x) :=
  (existsUnique_isStackAt x).choose

/-- It is read in every cut frame. -/
theorem isStackAt_stackComparison (x : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ ⦋0⦌) 0) :
    IsStackAt x (stackComparison x).hom :=
  (existsUnique_isStackAt x).choose_spec.1

/-- **The comparisons commute with the classes between places.** -/
theorem stackComparison_natural {n : SimplexCategory} {l : ℕ}
    (σ : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ n) l) {v w : Fin (l + 1)}
    {i j : Fin (n.len + 1)} {x y} {f : ∀ k, endWord (stackFace k x) ⟶ endWord (stackFace k y)}
    (hx : placeVertex σ v i = x) (hy : placeVertex σ w j = y)
    (hf : ∀ k, IsPlaceHom (σ.reindex (secondSelect (SimplexCategory.δ k) ⦋1⦌ n)) v w i j
      (stackFace k x) (stackFace k y) (f k)) :
    (f 2 ⊗ₘ f 0) ≫ (stackComparison y).hom = (stackComparison x).hom ≫ f 1 := by
  have hij : i ≤ j := (hf 1).2.2.1
  have h := isSplitAt_middle (σ.I 1)
  have hx' := isSplitAt_middle (x.I 1)
  have hy' := isSplitAt_middle (y.I 1)
  obtain ⟨a, P, S, hP⟩ := exists_straightened (stackFace 2 x) hx'.lowerHalf
  obtain ⟨b, Q, T, hQ⟩ := exists_straightened (stackFace 0 x) hx'.upperHalf
  obtain ⟨a', P', S', hP'⟩ := exists_straightened (stackFace 2 y) hy'.lowerHalf
  obtain ⟨b', Q', T', hQ'⟩ := exists_straightened (stackFace 0 y) hy'.upperHalf
  obtain ⟨φ₂, hφ₂⟩ := exists_standardSlide _ hP S
  obtain ⟨φ₀, hφ₀⟩ := exists_standardSlide _ hQ T
  obtain ⟨φ₁, hφ₁⟩ :=
    exists_standardSlide _ (hx'.hasFrameConfig_stack hP hQ) (S.stack T)
  obtain ⟨χ₂, hχ₂⟩ := exists_standardSlide _ hP' S'
  obtain ⟨χ₀, hχ₀⟩ := exists_standardSlide _ hQ' T'
  obtain ⟨χ₁, hχ₁⟩ :=
    exists_standardSlide _ (hy'.hasFrameConfig_stack hP' hQ') (S'.stack T')
  have a₂ := hφ₂.of_placeVertex (τ := rowFace 2 σ) (G := h.lowerHalf) (hf 2).1
    fun j q => by subst hx; fin_cases j <;> exact ⟨rfl, rfl⟩
  have a₀ := hφ₀.of_placeVertex (τ := rowFace 0 σ) (G := h.upperHalf) (hf 0).1
    fun j q => by subst hx; fin_cases j <;> exact ⟨rfl, rfl⟩
  have a₁ := hφ₁.of_placeVertex (τ := rowFace 1 σ) (G := h.longRow) (hf 1).1
    fun j q => by subst hx; fin_cases j <;> exact ⟨rfl, rfl⟩
  have b₂ := hχ₂.of_placeVertex (τ := rowFace 2 σ) (G := h.lowerHalf) (hf 2).2.1
    fun j q => by subst hy; fin_cases j <;> exact ⟨rfl, rfl⟩
  have b₀ := hχ₀.of_placeVertex (τ := rowFace 0 σ) (G := h.upperHalf) (hf 0).2.1
    fun j q => by subst hy; fin_cases j <;> exact ⟨rfl, rfl⟩
  have b₁ := hχ₁.of_placeVertex (τ := rowFace 1 σ) (G := h.longRow) (hf 1).2.1
    fun j q => by subst hy; fin_cases j <;> exact ⟨rfl, rfl⟩
  obtain ⟨g₂, hg₂⟩ := a₂.hasConfig.2.exists_wordJoins hij b₂.hasConfig.2 S S'
  obtain ⟨g₀, hg₀⟩ := a₀.hasConfig.2.exists_wordJoins hij b₀.hasConfig.2 T T'
  obtain ⟨g₁, hg₁⟩ := a₁.hasConfig.2.exists_wordJoins hij b₁.hasConfig.2
    (S.stack T) (S'.stack T')
  have n₂ : f 2 ≫ χ₂.hom = φ₂.hom ≫ g₂ :=
    SlidesFrame.natural hij (joinsFramed_standard.2 (hf 2).2.2.2) hg₂ a₂ b₂
  have n₀ : f 0 ≫ χ₀.hom = φ₀.hom ≫ g₀ :=
    SlidesFrame.natural hij (joinsFramed_standard.2 (hf 0).2.2.2) hg₀ a₀ b₀
  have n₁ : f 1 ≫ χ₁.hom = φ₁.hom ≫ g₁ :=
    SlidesFrame.natural hij (joinsFramed_standard.2 (hf 1).2.2.2) hg₁ a₁ b₁
  have ht := comp_eqToHom_of_heq_tensor (X := wordObj _) (X' := wordObj _)
    (h.heq_tensor_stackPlace hij hg₁ hg₂ hg₀) (wordObj_stack S T) (wordObj_stack S' T')
  have px := isStackAt_stackComparison x _ _ hx' S T _ _ _ hφ₂ hφ₀ hφ₁
  have py := isStackAt_stackComparison y _ _ hy' S' T' _ _ _ hχ₂ hχ₀ hχ₁
  refine (cancel_mono (χ₁.hom ≫ eqToHom (wordObj_stack S' T'))).1 ?_
  rw [Category.assoc, Category.assoc, ← py, tensorHom_comp_tensorHom, n₂, n₀,
    ← tensorHom_comp_tensorHom, px, reassoc_of% n₁, Category.assoc, Category.assoc, ← ht]

/-- **The product of stacking at vertices.** -/
def columnStack : VertexProduct stackData :=
  stackProductOfPlaces stackComparison fun σ _ _ _ _ _ _ _ hx hy hf =>
    stackComparison_natural σ hx hy hf

/-- The comparison between named vertices, in cut frames of these. -/
theorem columnStack_at (x : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ ⦋0⦌) 0)
    {xa xb xc : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0}
    (ha : vertexMap (P := stackLevels ⦋1⦌) (faceOp 2) x = xa)
    (hb : vertexMap (P := stackLevels ⦋1⦌) (faceOp 0) x = xb)
    (hc : vertexMap (P := stackLevels ⦋1⦌) (faceOp 1) x = xc) {c V : ExtSimplex 0 → ℝ}
    (h : IsSplitAt (x.I 1) c V) {A : BoxFrame xa.I} {B : BoxFrame xb.I} {C : BoxFrame xc.I}
    (hA : A.left = h.lowerHalf.left ∧ A.width = h.lowerHalf.width)
    (hB : B.left = h.upperHalf.left ∧ B.width = h.upperHalf.width)
    (hC : C.left = h.longRow.left ∧ C.width = h.longRow.width)
    {a b : ℕ} {P : PointConfig a} {Q : PointConfig b} {S : Straightening P} {T : Straightening Q}
    {f₂ : endWord xa ⟶ wordObj S} {f₀ : endWord xb ⟶ wordObj T}
    {f₁ : endWord xc ⟶ wordObj (S.stack T)}
    (hf₂ : StandardSlide xa A S f₂) (hf₀ : StandardSlide xb B T f₀)
    (hf₁ : StandardSlide xc C (S.stack T) f₁) :
    f₂ ⊗ₘ f₀ = (columnStack.at x ha hb hc).hom ≫ f₁ ≫ eqToHom (wordObj_stack S T) := by
  subst ha hb hc
  obtain rfl : A = h.lowerHalf := BoxFrame.ext_sides hA.1 hA.2
  obtain rfl : B = h.upperHalf := BoxFrame.ext_sides hB.1 hB.2
  obtain rfl : C = h.longRow := BoxFrame.ext_sides hC.1 hC.2
  refine (isStackAt_stackComparison x _ _ h S T _ _ _ hf₂ hf₀ hf₁).trans ?_
  simp [VertexProduct.at, columnStack, stackProductOfPlaces]
  exact congrArg (· ≫ f₁ ≫ eqToHom (wordObj_stack S T)) (Category.comp_id _).symm

end HigherFusion.Ribbon

end
