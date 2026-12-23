import Canon.HigherFusion.Ribbon.Proofs.SlideComp
import Canon.HigherFusion.Ribbon.Proofs.SplitFrames
import Canon.Tangle.FramedRibbon

/-!
# The tensor product of words at vertices

At a vertex of the level `2` of the first direction slide the three faces from their standard
frames to a frame split at the middle interval and its halves.  This compares the juxtaposition of
the words of the short faces with the word of the long one; the comparison does not depend on the
frame or the straightenings, and it commutes with the classes between all places.

## Main definitions

* `HigherFusion.Ribbon.StandardSlide`: slides out of the standard frame at a vertex.
* `HigherFusion.Ribbon.IsTensorAt`: comparisons read in every split frame.
* `HigherFusion.Ribbon.columnTensor`: the tensor product at vertices.

## Main results

* `HigherFusion.Ribbon.existsUnique_isTensorAt`.
* `HigherFusion.Ribbon.columnTensor_at`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

/-- The word of a straightening as an object. -/
abbrev wordObj {m : ℕ} {P : PointConfig m} (S : Straightening P) : TangleB.FT :=
  S.word

/-- The word of two straightenings side by side with half the speeds. -/
theorem wordObj_split {a b : ℕ} {P : PointConfig a} {Q : PointConfig b} (S : Straightening P)
    (T : Straightening Q) :
    wordObj ((S.juxtapose T).rescale (c := 1 / 2) one_half_pos) = wordObj S ⊗ wordObj T :=
  (Straightening.word_rescale _ _).trans (S.word_juxtapose T)

/-- A class equal to a tensor product, up to the words. -/
theorem comp_eqToHom_of_heq_tensor {X X' A A' B B' : TangleB.FT} {f : X ⟶ X'} {f₂ : A ⟶ A'}
    {f₀ : B ⟶ B'} (h : HEq f (FramedHom.tensor f₂ f₀)) (e : X = A ⊗ B) (e' : X' = A' ⊗ B') :
    f ≫ eqToHom e' = eqToHom e ≫ (f₂ ⊗ₘ f₀) := by
  subst e e'
  obtain rfl : f = f₂ ⊗ₘ f₀ := eq_of_heq h
  simp

/-- A class equal to straight strands is the morphism of the equality of the words. -/
theorem eq_eqToHom_of_heq_strands {X Y : TangleB.FT} {f : X ⟶ Y} (e : X = Y)
    (h : HEq f (FramedHom.strands X)) : f = eqToHom e := by
  subst e
  exact eq_of_heq h

section Classes

variable {k : Fin 3 → ℕ} {l m n : ℕ} {σ : OrientedTangSimplex k l} {F G : BoxFrame σ.I}
  {p q : ExtSimplex l} {i j : Fin (k 2 + 1)} {P : PointConfig m} {Q : PointConfig n}

/-- A slide as a morphism of words. -/
theorem HasFrameConfig.exists_wordSlide (h₀ : HasFrameConfig σ F p i P)
    (h₁ : HasFrameConfig σ G p i Q) (S : Straightening P) (T : Straightening Q) :
    ∃ f : wordObj S ⟶ wordObj T, SlidesFrame σ F G p i S T f :=
  h₀.exists_slidesFrame h₁ S T

/-- A class between places as a morphism of words. -/
theorem HasFrameConfig.exists_wordJoins (hij : i ≤ j) (h₀ : HasFrameConfig σ F p i P)
    (h₁ : HasFrameConfig σ F q j Q) (S : Straightening P) (T : Straightening Q) :
    ∃ f : wordObj S ⟶ wordObj T, JoinsFramed σ F p q i j S T f :=
  h₀.exists_joinsFramed hij h₁ S T

end Classes

section Standard

variable {a b : SimplexCategory} (y : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0)

/-- The class of the slide at a vertex from the standard frame and the chosen straightening to
another frame and straightening. -/
def StandardSlide (G : BoxFrame y.I) {m : ℕ} {P : PointConfig m} (S : Straightening P)
    (f : endWord y ⟶ wordObj S) : Prop :=
  SlidesFrame y (BoxFrame.standard y.I) G (ExtSimplex.vertex 0) 0 (endData y).straightening S f

/-- Such slides exist and are invertible. -/
theorem exists_standardSlide {G : BoxFrame y.I} {m : ℕ} {P : PointConfig m}
    (hP : HasFrameConfig y G (ExtSimplex.vertex 0) 0 P) (S : Straightening P) :
    ∃ f : endWord y ≅ wordObj S, StandardSlide y G S f.hom := by
  have h₀ : HasFrameConfig y (BoxFrame.standard y.I) (ExtSimplex.vertex 0) 0
      (endData y).config := (endData y).hasConfig
  obtain ⟨f, hf⟩ := h₀.exists_slidesFrame hP (endData y).straightening S
  obtain ⟨g, hg⟩ := hP.exists_slidesFrame h₀ S (endData y).straightening
  exact ⟨⟨f, g, hf.comp_reverse hg, hg.comp_reverse hf⟩, hf⟩

/-- A straightened configuration exists in every frame. -/
theorem exists_straightened (G : BoxFrame y.I) :
    ∃ (m : ℕ) (P : PointConfig m) (_ : Straightening P),
      HasFrameConfig y G (ExtSimplex.vertex 0) 0 P := by
  obtain ⟨m, P, hP⟩ := exists_hasFrameConfig y G (ExtSimplex.vertex 0) 0
  obtain ⟨S⟩ := P.exists_straightening
  exact ⟨m, P, S, hP⟩

end Standard

variable {x : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ ⦋0⦌) 0}

/-- A comparison of the words of the faces that is read in every split frame: followed by the
slide of the long face it is the tensor product of those of the short ones. -/
def IsTensorAt (x : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ ⦋0⦌) 0)
    (ψ : endWord (tensorFace 2 x) ⊗ endWord (tensorFace 0 x) ⟶ endWord (tensorFace 1 x)) : Prop :=
  ∀ (c V : ExtSimplex 0 → ℝ) (h : IsSplitAt (x.I 0) c V) {a b : ℕ} {P : PointConfig a}
    {Q : PointConfig b} (S : Straightening P) (T : Straightening Q)
    (f₂ : endWord (tensorFace 2 x) ⟶ wordObj S) (f₀ : endWord (tensorFace 0 x) ⟶ wordObj T)
    (f₁ : endWord (tensorFace 1 x) ⟶ wordObj ((S.juxtapose T).rescale (c := 1 / 2) one_half_pos)),
    StandardSlide (tensorFace 2 x) h.leftHalf S f₂ →
    StandardSlide (tensorFace 0 x) h.rightHalf T f₀ →
    StandardSlide (tensorFace 1 x) h.long ((S.juxtapose T).rescale one_half_pos) f₁ →
    f₂ ⊗ₘ f₀ = ψ ≫ f₁ ≫ eqToHom (wordObj_split S T)

/-- The middle of the middle interval and the whole length give a split frame. -/
theorem isSplitAt_middle {l : ℕ} (J : IntSimplex 2 l) :
    IsSplitAt J (middle J 1) fun p => J.b (Fin.last 2) p - J.a 0 p := by
  refine ⟨(isSmooth_frame J).2.2 1, (J.smooth_b _).sub (J.smooth_a 0),
    fun p => sub_pos.2 (J.a_zero_lt_b_last p), fun p => (middle_mem J 1 p).1, fun p => ?_,
    fun p => ?_⟩
  · linarith [(middle_mem J 1 p).2.2, J.lt 0 p]
  · have := (middle_mem J 1 p).2.1
    have := J.lt (Fin.last 2) p
    show J.a (Fin.last 2) p ≤ _
    linarith

/-- **There is one comparison of the words read in every split frame**, an isomorphism. -/
theorem existsUnique_isTensorAt (x : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ ⦋0⦌) 0) :
    ∃ ψ : endWord (tensorFace 2 x) ⊗ endWord (tensorFace 0 x) ≅ endWord (tensorFace 1 x),
      IsTensorAt x ψ.hom ∧ ∀ ψ', IsTensorAt x ψ' → ψ' = ψ.hom := by
  have h := isSplitAt_middle (x.I 0)
  obtain ⟨a, P, S, hP⟩ := exists_straightened (tensorFace 2 x) h.leftHalf
  obtain ⟨b, Q, T, hQ⟩ := exists_straightened (tensorFace 0 x) h.rightHalf
  have hR := h.hasFrameConfig hP hQ
  obtain ⟨φ₂, hφ₂⟩ := exists_standardSlide _ hP S
  obtain ⟨φ₀, hφ₀⟩ := exists_standardSlide _ hQ T
  obtain ⟨φ₁, hφ₁⟩ := exists_standardSlide _ hR ((S.juxtapose T).rescale one_half_pos)
  let ψ := (φ₂ ⊗ᵢ φ₀) ≪≫ (φ₁ ≪≫ eqToIso (wordObj_split S T)).symm
  have hψ : φ₂.hom ⊗ₘ φ₀.hom = ψ.hom ≫ φ₁.hom ≫ eqToHom (wordObj_split S T) := by
    simp [ψ]
  refine ⟨ψ, fun c' V' h' {a' b' P' Q'} S' T' f₂ f₀ f₁ hf₂ hf₀ hf₁ => ?_, fun ψ' hψ' => ?_⟩
  · obtain ⟨d₂, hd₂⟩ := hP.exists_wordSlide (SlidesFrame.hasConfig hf₂).2 S S'
    obtain ⟨d₀, hd₀⟩ := hQ.exists_wordSlide (SlidesFrame.hasConfig hf₀).2 T T'
    obtain ⟨d₁, hd₁⟩ := hR.exists_wordSlide (SlidesFrame.hasConfig hf₁).2
      ((S.juxtapose T).rescale one_half_pos) ((S'.juxtapose T').rescale one_half_pos)
    have e₂ : φ₂.hom ≫ d₂ = f₂ := (SlidesFrame.comp hφ₂ hd₂).unique hf₂
    have e₀ : φ₀.hom ≫ d₀ = f₀ := (SlidesFrame.comp hφ₀ hd₀).unique hf₀
    have e₁ : φ₁.hom ≫ d₁ = f₁ := (SlidesFrame.comp hφ₁ hd₁).unique hf₁
    have ht := comp_eqToHom_of_heq_tensor (X := wordObj _) (X' := wordObj _)
      (h.heq_tensor_slide h' hd₁ hd₂ hd₀) (wordObj_split S T) (wordObj_split S' T')
    rw [← e₂, ← e₀, ← e₁, ← tensorHom_comp_tensorHom, hψ]
    simp only [Category.assoc]
    rw [← ht]
  · have := hψ' _ _ h S T _ _ _ hφ₂ hφ₀ hφ₁
    rw [hψ] at this
    exact ((cancel_mono (φ₁.hom ≫ eqToHom (wordObj_split S T))).1 this).symm

/-- The comparison of the words at a vertex. -/
def tensorComparison (x : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ ⦋0⦌) 0) :
    endWord (tensorFace 2 x) ⊗ endWord (tensorFace 0 x) ≅ endWord (tensorFace 1 x) :=
  (existsUnique_isTensorAt x).choose

/-- It is read in every split frame. -/
theorem isTensorAt_tensorComparison (x : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ ⦋0⦌) 0) :
    IsTensorAt x (tensorComparison x).hom :=
  (existsUnique_isTensorAt x).choose_spec.1

/-- Slides of vertices at places are slides of the simplex. -/
theorem StandardSlide.of_placeVertex {a b n : SimplexCategory} {l : ℕ}
    {τ : OrientedTangSimplex (columnLevel a b n) l} {v : Fin (l + 1)} {i : Fin (n.len + 1)}
    {y : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0} (hy : placeVertex τ v i = y)
    {G : BoxFrame τ.I} {G' : BoxFrame y.I}
    (hG : ∀ j q, G'.left j q = G.left j (ExtSimplex.map (fun _ : Fin 1 => v) q) ∧
      G'.width j q = G.width j (ExtSimplex.map (fun _ : Fin 1 => v) q))
    {m : ℕ} {P : PointConfig m} {S : Straightening P} {f : endWord y ⟶ wordObj S}
    (h : StandardSlide y G' S f) :
    SlidesFrame τ (BoxFrame.standard τ.I) G (ExtSimplex.vertex v) i (endData y).straightening S
      f :=
  SlidesFrame.of_placeVertex hy (fun j q => by subst hy; fin_cases j <;> exact ⟨rfl, rfl⟩) hG h

/-- **The comparisons commute with the classes between places.** -/
theorem tensorComparison_natural {n : SimplexCategory} {l : ℕ}
    (σ : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ n) l) {v w : Fin (l + 1)}
    {i j : Fin (n.len + 1)} {x y} {f : ∀ k, endWord (tensorFace k x) ⟶ endWord (tensorFace k y)}
    (hx : placeVertex σ v i = x) (hy : placeVertex σ w j = y)
    (hf : ∀ k, IsPlaceHom (σ.reindex (firstSelect (SimplexCategory.δ k) ⦋1⦌ n)) v w i j
      (tensorFace k x) (tensorFace k y) (f k)) :
    (f 2 ⊗ₘ f 0) ≫ (tensorComparison y).hom = (tensorComparison x).hom ≫ f 1 := by
  have hij : i ≤ j := (hf 1).2.2.1
  have h := isSplitAt_middle (σ.I 0)
  have hx' := isSplitAt_middle (x.I 0)
  have hy' := isSplitAt_middle (y.I 0)
  obtain ⟨a, P, S, hP⟩ := exists_straightened (tensorFace 2 x) hx'.leftHalf
  obtain ⟨b, Q, T, hQ⟩ := exists_straightened (tensorFace 0 x) hx'.rightHalf
  obtain ⟨a', P', S', hP'⟩ := exists_straightened (tensorFace 2 y) hy'.leftHalf
  obtain ⟨b', Q', T', hQ'⟩ := exists_straightened (tensorFace 0 y) hy'.rightHalf
  obtain ⟨φ₂, hφ₂⟩ := exists_standardSlide _ hP S
  obtain ⟨φ₀, hφ₀⟩ := exists_standardSlide _ hQ T
  obtain ⟨φ₁, hφ₁⟩ :=
    exists_standardSlide _ (hx'.hasFrameConfig hP hQ) ((S.juxtapose T).rescale one_half_pos)
  obtain ⟨χ₂, hχ₂⟩ := exists_standardSlide _ hP' S'
  obtain ⟨χ₀, hχ₀⟩ := exists_standardSlide _ hQ' T'
  obtain ⟨χ₁, hχ₁⟩ :=
    exists_standardSlide _ (hy'.hasFrameConfig hP' hQ') ((S'.juxtapose T').rescale one_half_pos)
  have a₂ := hφ₂.of_placeVertex (τ := levelFace 2 σ) (G := h.leftHalf) (hf 2).1
    fun j q => by subst hx; fin_cases j <;> exact ⟨rfl, rfl⟩
  have a₀ := hφ₀.of_placeVertex (τ := levelFace 0 σ) (G := h.rightHalf) (hf 0).1
    fun j q => by subst hx; fin_cases j <;> exact ⟨rfl, rfl⟩
  have a₁ := hφ₁.of_placeVertex (τ := levelFace 1 σ) (G := h.long) (hf 1).1
    fun j q => by subst hx; fin_cases j <;> exact ⟨rfl, rfl⟩
  have b₂ := hχ₂.of_placeVertex (τ := levelFace 2 σ) (G := h.leftHalf) (hf 2).2.1
    fun j q => by subst hy; fin_cases j <;> exact ⟨rfl, rfl⟩
  have b₀ := hχ₀.of_placeVertex (τ := levelFace 0 σ) (G := h.rightHalf) (hf 0).2.1
    fun j q => by subst hy; fin_cases j <;> exact ⟨rfl, rfl⟩
  have b₁ := hχ₁.of_placeVertex (τ := levelFace 1 σ) (G := h.long) (hf 1).2.1
    fun j q => by subst hy; fin_cases j <;> exact ⟨rfl, rfl⟩
  obtain ⟨g₂, hg₂⟩ := a₂.hasConfig.2.exists_wordJoins hij b₂.hasConfig.2 S S'
  obtain ⟨g₀, hg₀⟩ := a₀.hasConfig.2.exists_wordJoins hij b₀.hasConfig.2 T T'
  obtain ⟨g₁, hg₁⟩ := a₁.hasConfig.2.exists_wordJoins hij b₁.hasConfig.2
    ((S.juxtapose T).rescale one_half_pos) ((S'.juxtapose T').rescale one_half_pos)
  have n₂ : f 2 ≫ χ₂.hom = φ₂.hom ≫ g₂ :=
    SlidesFrame.natural hij (joinsFramed_standard.2 (hf 2).2.2.2) hg₂ a₂ b₂
  have n₀ : f 0 ≫ χ₀.hom = φ₀.hom ≫ g₀ :=
    SlidesFrame.natural hij (joinsFramed_standard.2 (hf 0).2.2.2) hg₀ a₀ b₀
  have n₁ : f 1 ≫ χ₁.hom = φ₁.hom ≫ g₁ :=
    SlidesFrame.natural hij (joinsFramed_standard.2 (hf 1).2.2.2) hg₁ a₁ b₁
  have ht := comp_eqToHom_of_heq_tensor (X := wordObj _) (X' := wordObj _)
    (h.heq_tensor_place hij hg₁ hg₂ hg₀) (wordObj_split S T) (wordObj_split S' T')
  have px := isTensorAt_tensorComparison x _ _ hx' S T _ _ _ hφ₂ hφ₀ hφ₁
  have py := isTensorAt_tensorComparison y _ _ hy' S' T' _ _ _ hχ₂ hχ₀ hχ₁
  refine (cancel_mono (χ₁.hom ≫ eqToHom (wordObj_split S' T'))).1 ?_
  rw [Category.assoc, Category.assoc, ← py, tensorHom_comp_tensorHom, n₂, n₀,
    ← tensorHom_comp_tensorHom, px, reassoc_of% n₁, Category.assoc, Category.assoc, ← ht]

/-- **The tensor product of words at vertices.** -/
def columnTensor : VertexProduct tensorData :=
  tensorProductOfPlaces tensorComparison fun σ _ _ _ _ _ _ _ hx hy hf =>
    tensorComparison_natural σ hx hy hf

/-- The comparison between named vertices, in split frames of these. -/
theorem columnTensor_at (x : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ ⦋0⦌) 0)
    {xa xb xc : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0}
    (ha : vertexMap (P := tensorLevels ⦋1⦌) (faceOp 2) x = xa)
    (hb : vertexMap (P := tensorLevels ⦋1⦌) (faceOp 0) x = xb)
    (hc : vertexMap (P := tensorLevels ⦋1⦌) (faceOp 1) x = xc) {c V : ExtSimplex 0 → ℝ}
    (h : IsSplitAt (x.I 0) c V) {A : BoxFrame xa.I} {B : BoxFrame xb.I} {C : BoxFrame xc.I}
    (hA : A.left = h.leftHalf.left ∧ A.width = h.leftHalf.width)
    (hB : B.left = h.rightHalf.left ∧ B.width = h.rightHalf.width)
    (hC : C.left = h.long.left ∧ C.width = h.long.width)
    {a b : ℕ} {P : PointConfig a} {Q : PointConfig b} {S : Straightening P} {T : Straightening Q}
    {f₂ : endWord xa ⟶ wordObj S} {f₀ : endWord xb ⟶ wordObj T}
    {f₁ : endWord xc ⟶ wordObj ((S.juxtapose T).rescale (c := 1 / 2) one_half_pos)}
    (hf₂ : StandardSlide xa A S f₂) (hf₀ : StandardSlide xb B T f₀)
    (hf₁ : StandardSlide xc C ((S.juxtapose T).rescale one_half_pos) f₁) :
    f₂ ⊗ₘ f₀ = (columnTensor.at x ha hb hc).hom ≫ f₁ ≫ eqToHom (wordObj_split S T) := by
  subst ha hb hc
  obtain rfl : A = h.leftHalf := BoxFrame.ext_sides hA.1 hA.2
  obtain rfl : B = h.rightHalf := BoxFrame.ext_sides hB.1 hB.2
  obtain rfl : C = h.long := BoxFrame.ext_sides hC.1 hC.2
  refine (isTensorAt_tensorComparison x _ _ h S T _ _ _ hf₂ hf₀ hf₁).trans ?_
  simp [VertexProduct.at, columnTensor, tensorProductOfPlaces]
  exact congrArg (· ≫ f₁ ≫ eqToHom (wordObj_split S T)) (Category.comp_id _).symm

end HigherFusion.Ribbon

end
