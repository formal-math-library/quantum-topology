/-
A seam stacked on the seam of a tensored multiplication.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Slide

/-!
# Stacked seams

Let a seam open `m ≫ d` and another one `m₁ ≫ d₁`, both mates of associators.  If the two ways of
bracketing the products after the holes differ by a comparison `θ`, a loop of the middle of the
seam of `m ≫ d` passes the associator as the same loop in the seam of `m₁ ≫ d₁`.  For the
multiplication of a pseudomonoid the comparison is the pentagon.

## Main results

* `BordismPresentation.Planar.eq_of_mate`: a cell into `_ ≫ d` is determined by its mate.
* `BordismPresentation.Planar.slideCommutes_of_comparison`.
-/

universe w v u

open CategoryTheory Bicategory

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B] {a b b₂ c z : B} {m : b ⟶ a} {d : a ⟶ b}
  {d₁ : b ⟶ c} {m₁ : c ⟶ b} {a₀ : c ⟶ b₂} {n : b₂ ⟶ b}

/-- A cell into `f ≫ d` is determined by its mate into `f`. -/
theorem eq_of_mate {x : B} {s : x ⟶ b} {f : x ⟶ a} (η : 𝟙 b ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a)
    (hz : rightZigzag η ε = (ρ_ d).hom ≫ (λ_ d).inv) {Y Y' : s ⟶ f ≫ d}
    (h : 𝟙 (s ≫ m) ⊗≫ Y ▷ m ⊗≫ f ◁ ε ⊗≫ 𝟙 f = 𝟙 (s ≫ m) ⊗≫ Y' ▷ m ⊗≫ f ◁ ε ⊗≫ 𝟙 f) :
    Y = Y' := by
  have e : ∀ W : s ⟶ f ≫ d, W =
      𝟙 s ⊗≫ s ◁ η ⊗≫ (𝟙 (s ≫ m) ⊗≫ W ▷ m ⊗≫ f ◁ ε ⊗≫ 𝟙 f) ▷ d ⊗≫ 𝟙 (f ≫ d) := fun W => by
    symm
    calc
      _ = 𝟙 s ⊗≫ (s ◁ η ≫ W ▷ (m ≫ d)) ⊗≫ f ◁ ε ▷ d ⊗≫ 𝟙 (f ≫ d) := by bicategory
      _ = 𝟙 s ⊗≫ W ⊗≫ f ◁ rightZigzag η ε ⊗≫ 𝟙 (f ≫ d) := by
        rw [whisker_exchange]; simp only [rightZigzag]; bicategory
      _ = W := by rw [hz]; bicategory
  rw [e Y, e Y', h]

/-- **A loop passes stacked seams.**  The comparison `θ` lines up the associators of the two
seams with those of the seam before the associator. -/
theorem slideCommutes_of_comparison (φ : d₁ ≫ a₀ ≫ n ≅ m ≫ d) (α : m₁ ≫ m ≅ a₀ ≫ n ≫ m)
    (η : 𝟙 b ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a) (hz : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv)
    (hz' : rightZigzag η ε = (ρ_ d).hom ≫ (λ_ d).inv) (c₁ : d₁ ≫ m₁ ⟶ 𝟙 b)
    (hφ : φ.hom = closeSeam η c₁ α.inv) (η₁ : 𝟙 c ⟶ m₁ ≫ d₁)
    (hz₁ : leftZigzag η₁ c₁ = (λ_ m₁).hom ≫ (ρ_ m₁).inv) {d₂ : c ⟶ z} {n₂ : z ⟶ c}
    (c₂ : d₂ ≫ n₂ ⟶ 𝟙 c) {R K : z ⟶ c} (φ₂ : d₂ ≫ R ≅ m₁ ≫ d₁)
    (α₂ : n₂ ≫ m₁ ≅ R ≫ m₁)
    (hφ₂ : 𝟙 ((d₂ ≫ R) ≫ m₁) ⊗≫ φ₂.hom ▷ m₁ ⊗≫ m₁ ◁ c₁ ⊗≫ 𝟙 m₁ =
      𝟙 ((d₂ ≫ R) ≫ m₁) ⊗≫ d₂ ◁ α₂.inv ⊗≫ c₂ ▷ m₁ ⊗≫ 𝟙 m₁)
    (G : K ≫ m₁ ⟶ n₂ ≫ a₀ ≫ n) (θ : R ≫ a₀ ≫ n ⟶ K ≫ a₀ ≫ n)
    (hθ : 𝟙 ((R ≫ a₀ ≫ n) ≫ m) ⊗≫ R ◁ α.inv ⊗≫ α₂.inv ▷ m ⊗≫ 𝟙 (n₂ ≫ m₁ ≫ m) =
      𝟙 ((R ≫ a₀ ≫ n) ≫ m) ⊗≫ θ ▷ m ⊗≫ K ◁ α.inv ⊗≫ G ▷ m ⊗≫ n₂ ◁ α.inv ⊗≫
        𝟙 (n₂ ≫ m₁ ≫ m))
    (f : 𝟙 c ⟶ 𝟙 c) (f₂ : 𝟙 z ⟶ 𝟙 z) (hK : outLoop K f = inLoop f₂ K) :
    𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ (a₀ ≫ n) ◁ (φ.inv ≫ d₁ ◁ inLoop f (a₀ ≫ n) ≫ φ.hom) ⊗≫
        α.inv ▷ d ⊗≫ 𝟙 (m₁ ≫ m ≫ d) =
      𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫
        (φ₂.inv ≫ d₂ ◁ inLoop f₂ R ≫ φ₂.hom) ▷ (a₀ ≫ n) ⊗≫
        m₁ ◁ φ.hom ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by
  let J : d₂ ≫ K ⟶ (a₀ ≫ n) ≫ d₁ :=
    𝟙 _ ⊗≫ (d₂ ≫ K) ◁ η₁ ⊗≫ d₂ ◁ G ▷ d₁ ⊗≫ c₂ ▷ ((a₀ ≫ n) ≫ d₁) ⊗≫ 𝟙 _
  let Y₁ : ((a₀ ≫ n) ≫ d₁) ≫ a₀ ≫ n ⟶ (m₁ ≫ m) ≫ d :=
    𝟙 _ ⊗≫ (a₀ ≫ n) ◁ φ.hom ⊗≫ α.inv ▷ d ⊗≫ 𝟙 _
  let Y₂ : (d₂ ≫ R) ≫ a₀ ≫ n ⟶ (m₁ ≫ m) ≫ d :=
    𝟙 _ ⊗≫ φ₂.hom ▷ (a₀ ≫ n) ⊗≫ m₁ ◁ φ.hom ⊗≫ 𝟙 _
  let Z : (d₂ ≫ R) ≫ a₀ ≫ n ⟶ ((a₀ ≫ n) ≫ d₁) ≫ a₀ ≫ n :=
    (α_ _ _ _).hom ≫ d₂ ◁ θ ≫ (α_ _ _ _).inv ≫ J ▷ (a₀ ≫ n)
  have hc := closeSeam_whiskerRight η ε hz c₁ α.inv
  rw [← hφ] at hc
  have hJ : 𝟙 ((d₂ ≫ K) ≫ m₁) ⊗≫ J ▷ m₁ ⊗≫ (a₀ ≫ n) ◁ c₁ ⊗≫ 𝟙 (a₀ ≫ n) =
      𝟙 ((d₂ ≫ K) ≫ m₁) ⊗≫ d₂ ◁ G ⊗≫ c₂ ▷ (a₀ ≫ n) ⊗≫ 𝟙 (a₀ ≫ n) := by
    calc
      _ = 𝟙 _ ⊗≫ (d₂ ≫ K) ◁ η₁ ▷ m₁ ⊗≫ d₂ ◁ G ▷ (d₁ ≫ m₁) ⊗≫
          (c₂ ▷ ((a₀ ≫ n) ≫ d₁ ≫ m₁) ≫ 𝟙 c ◁ ((a₀ ≫ n) ◁ c₁)) ⊗≫ 𝟙 (a₀ ≫ n) := by
        simp only [J]; bicategory
      _ = 𝟙 _ ⊗≫ (d₂ ≫ K) ◁ η₁ ▷ m₁ ⊗≫
          d₂ ◁ (G ▷ (d₁ ≫ m₁) ≫ (n₂ ≫ a₀ ≫ n) ◁ c₁) ⊗≫
            c₂ ▷ (a₀ ≫ n) ⊗≫ 𝟙 (a₀ ≫ n) := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (d₂ ≫ K) ◁ leftZigzag η₁ c₁ ⊗≫ d₂ ◁ G ⊗≫
          c₂ ▷ (a₀ ≫ n) ⊗≫ 𝟙 (a₀ ≫ n) := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = _ := by rw [hz₁]; bicategory
  have key : Z ≫ Y₁ = Y₂ := by
    refine eq_of_mate η ε hz' ?_
    calc
      _ = 𝟙 _ ⊗≫ Z ▷ m ⊗≫ (a₀ ≫ n) ◁
            (𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m) ⊗≫ φ.hom ▷ m ⊗≫ 𝟙 ((m ≫ d) ≫ m)) ⊗≫
          (α.inv ▷ (d ≫ m) ≫ (m₁ ≫ m) ◁ ε) ⊗≫ 𝟙 (m₁ ≫ m) := by
        simp only [Y₁]; bicategory
      _ = 𝟙 _ ⊗≫ Z ▷ m ⊗≫ (a₀ ≫ n) ◁
            (𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m) ⊗≫ φ.hom ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m) ⊗≫
          α.inv ⊗≫ 𝟙 (m₁ ≫ m) := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ d₂ ◁ θ ▷ m ⊗≫ (J ▷ ((a₀ ≫ n) ≫ m) ≫
            ((a₀ ≫ n) ≫ d₁) ◁ ((α_ a₀ n m).hom ≫ α.inv)) ⊗≫
          (a₀ ≫ n) ◁ c₁ ▷ m ⊗≫ α.inv ⊗≫ 𝟙 (m₁ ≫ m) := by
        rw [hc]; simp only [Z]; bicategory
      _ = 𝟙 _ ⊗≫ d₂ ◁ θ ▷ m ⊗≫ (d₂ ≫ K) ◁ α.inv ⊗≫
            (𝟙 ((d₂ ≫ K) ≫ m₁) ⊗≫ J ▷ m₁ ⊗≫ (a₀ ≫ n) ◁ c₁ ⊗≫ 𝟙 (a₀ ≫ n)) ▷ m ⊗≫
          α.inv ⊗≫ 𝟙 (m₁ ≫ m) := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ d₂ ◁ θ ▷ m ⊗≫ (d₂ ≫ K) ◁ α.inv ⊗≫ d₂ ◁ G ▷ m ⊗≫
          (c₂ ▷ ((a₀ ≫ n) ≫ m) ≫ 𝟙 c ◁ ((α_ a₀ n m).hom ≫ α.inv)) ⊗≫ 𝟙 (m₁ ≫ m) := by
        rw [hJ]; bicategory
      _ = 𝟙 _ ⊗≫ d₂ ◁ (𝟙 ((R ≫ a₀ ≫ n) ≫ m) ⊗≫ θ ▷ m ⊗≫ K ◁ α.inv ⊗≫ G ▷ m ⊗≫
            n₂ ◁ α.inv ⊗≫ 𝟙 (n₂ ≫ m₁ ≫ m)) ⊗≫ c₂ ▷ (m₁ ≫ m) ⊗≫ 𝟙 (m₁ ≫ m) := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (d₂ ≫ R) ◁ α.inv ⊗≫
            (𝟙 ((d₂ ≫ R) ≫ m₁) ⊗≫ d₂ ◁ α₂.inv ⊗≫ c₂ ▷ m₁ ⊗≫ 𝟙 m₁) ▷ m ⊗≫
          𝟙 (m₁ ≫ m) := by
        rw [← hθ]; bicategory
      _ = 𝟙 _ ⊗≫ ((d₂ ≫ R) ◁ ((α_ a₀ n m).hom ≫ α.inv) ≫ φ₂.hom ▷ (m₁ ≫ m)) ⊗≫
            m₁ ◁ c₁ ▷ m ⊗≫ 𝟙 (m₁ ≫ m) := by
        rw [← hφ₂]; bicategory
      _ = 𝟙 _ ⊗≫ φ₂.hom ▷ ((a₀ ≫ n) ≫ m) ⊗≫ m₁ ◁
            (𝟙 ((d₁ ≫ a₀ ≫ n) ≫ m) ⊗≫ d₁ ◁ α.inv ⊗≫ c₁ ▷ m ⊗≫ 𝟙 m) ⊗≫
          𝟙 (m₁ ≫ m) := by
        rw [whisker_exchange]; bicategory
      _ = _ := by
        rw [← hc]; simp only [Y₂]; bicategory
  have hZ : (d₂ ◁ inLoop f₂ R) ▷ (a₀ ≫ n) ≫ Z =
      Z ≫ (α_ _ _ _).hom ≫ (a₀ ≫ n) ◁ (d₁ ◁ inLoop f (a₀ ≫ n)) ≫ (α_ _ _ _).inv := by
    have hθ' : inLoop f₂ R ▷ (a₀ ≫ n) ≫ θ = θ ≫ inLoop f₂ K ▷ (a₀ ≫ n) := by
      rw [← inLoop_comp₁, ← inLoop_comp₁, inLoop_natural]
    have hJ' : (α_ d₂ K (a₀ ≫ n)).inv ≫ (d₂ ◁ inLoop f₂ K) ▷ (a₀ ≫ n) ≫ J ▷ (a₀ ≫ n) =
        (α_ d₂ K (a₀ ≫ n)).inv ≫ J ▷ (a₀ ≫ n) ≫
          ((a₀ ≫ n) ≫ d₁) ◁ inLoop f (a₀ ≫ n) := by
      rw [← hK, ← outLoop_comp₂, ← comp_whiskerRight, outLoop_natural, comp_whiskerRight,
        outLoop_whiskerRight]
    calc
      _ = (α_ _ _ _).hom ≫ d₂ ◁ (inLoop f₂ R ▷ (a₀ ≫ n) ≫ θ) ≫ (α_ _ _ _).inv ≫
          J ▷ (a₀ ≫ n) := by simp [Z]
      _ = (α_ _ _ _).hom ≫ d₂ ◁ θ ≫ ((α_ d₂ K (a₀ ≫ n)).inv ≫
          (d₂ ◁ inLoop f₂ K) ▷ (a₀ ≫ n) ≫ J ▷ (a₀ ≫ n)) := by rw [hθ']; simp
      _ = _ := by rw [hJ']; simp [Z]
  symm
  calc
    _ = 𝟙 _ ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫ φ₂.inv ▷ (a₀ ≫ n) ⊗≫
        ((d₂ ◁ inLoop f₂ R) ▷ (a₀ ≫ n) ≫ Y₂) ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by
      simp only [Y₂]; bicategory
    _ = 𝟙 _ ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫ φ₂.inv ▷ (a₀ ≫ n) ⊗≫
        Z ⊗≫ (a₀ ≫ n) ◁ (d₁ ◁ inLoop f (a₀ ≫ n)) ⊗≫ Y₁ ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by
      rw [← key, reassoc_of% hZ]; bicategory
    _ = 𝟙 _ ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫ φ₂.inv ▷ (a₀ ≫ n) ⊗≫
        (Z ≫ Y₁) ⊗≫ α.hom ▷ d ⊗≫ (a₀ ≫ n) ◁ (φ.inv ≫ d₁ ◁ inLoop f (a₀ ≫ n)) ⊗≫
          Y₁ ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by
      symm
      calc
        _ = 𝟙 _ ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫ φ₂.inv ▷ (a₀ ≫ n) ⊗≫
            Z ⊗≫ (a₀ ≫ n) ◁ φ.hom ⊗≫ (α.inv ≫ α.hom) ▷ d ⊗≫
            (a₀ ≫ n) ◁ (φ.inv ≫ d₁ ◁ inLoop f (a₀ ≫ n)) ⊗≫
              Y₁ ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by simp only [Y₁]; bicategory
        _ = 𝟙 _ ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫ φ₂.inv ▷ (a₀ ≫ n) ⊗≫
            Z ⊗≫ (a₀ ≫ n) ◁ ((φ.hom ≫ φ.inv) ≫ d₁ ◁ inLoop f (a₀ ≫ n)) ⊗≫
              Y₁ ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by rw [α.inv_hom_id]; bicategory
        _ = _ := by rw [φ.hom_inv_id, Category.id_comp]
    _ = 𝟙 _ ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫ (φ₂.inv ≫ φ₂.hom) ▷ (a₀ ≫ n) ⊗≫
        m₁ ◁ φ.hom ⊗≫ α.hom ▷ d ⊗≫ (a₀ ≫ n) ◁ (φ.inv ≫ d₁ ◁ inLoop f (a₀ ≫ n)) ⊗≫
          Y₁ ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by
      rw [key]; simp only [Y₂]; bicategory
    _ = 𝟙 _ ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ (φ.inv ≫ φ.hom) ⊗≫ α.hom ▷ d ⊗≫
        (a₀ ≫ n) ◁ (φ.inv ≫ d₁ ◁ inLoop f (a₀ ≫ n)) ⊗≫ Y₁ ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by
      rw [φ₂.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (α.inv ≫ α.hom) ▷ d ⊗≫
        (a₀ ≫ n) ◁ (φ.inv ≫ d₁ ◁ inLoop f (a₀ ≫ n)) ⊗≫ Y₁ ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by
      rw [φ.inv_hom_id]; bicategory
    _ = _ := by rw [α.inv_hom_id]; simp only [Y₁]; bicategory

end BordismPresentation.Planar
