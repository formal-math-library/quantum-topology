/-
The downward strands of the 2-category of Khovanov and Lauda, for its tests.
-/
import Canon.KacMoody.TwoCategory.Sanity.Witnesses.Relations

/-!
# Quiver Hecke relations on downward strands

In a 2-category whose relations contain the common ones, the strand `F_i` is right adjoint to the
strand `E_i`. The mates of the dots and crossings of the strands `E_i` are dots and crossings of the
strands `F_i`. With the crossing of `F_i` and `F_j` divided by a unit `t_ij`, where `t_ii = 1`, they
satisfy the quiver Hecke relations for the matrix `Q_ij / (t_ij t_ji)`, those of the strands of one
colour with the opposite sign.

The weights of the regions are named, with proofs of the equations between them: so the strands
`F_i F_j` and `F_j F_i` between two weights are parallel 1-morphisms.
-/

namespace KacMoody.Sanity

universe u v w w'

open CategoryTheory PresentedBicategory Bicategory

section Endomorphisms

variable {B : Type*} [Bicategory B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}
  (adj : Bicategory.Adjunction l r)

/-- The conjugate of an endomorphism of a left adjoint, an endomorphism of the right adjoint. -/
def conjEnd (x : End l) : End r := conjugateEquiv adj adj x

/-- Conjugation reverses products. -/
theorem conjEnd_mul (x y : End l) : conjEnd adj (x * y) = conjEnd adj y * conjEnd adj x :=
  (conjugateEquiv_comp adj adj adj x y).symm

/-- The conjugate of the identity is the identity. -/
theorem conjEnd_one : conjEnd adj 1 = 1 := conjugateEquiv_id adj

/-- The conjugate of a power. -/
theorem conjEnd_pow (x : End l) (n : ℕ) : conjEnd adj (x ^ n) = conjEnd adj x ^ n := by
  induction n with
  | zero => exact conjEnd_one adj
  | succ n ih => rw [pow_succ, conjEnd_mul, ih, pow_succ']

/-- The conjugates of commuting endomorphisms commute. -/
theorem commute_conjEnd {x y : End l} (h : Commute x y) :
    Commute (conjEnd adj x) (conjEnd adj y) := by
  rw [commute_iff_eq, ← conjEnd_mul, ← conjEnd_mul, h.eq]

end Endomorphisms

section Conjugates

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type*} [CommRing k]
  [∀ a b : B, Linear k (a ⟶ b)]

variable (B k) in
/-- Writing a 1-morphism beside 2-morphisms is linear. -/
def WhiskerLinear : Prop :=
  (∀ {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η θ : g ⟶ g'),
      f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ) ∧
    ∀ {a b c : B} {f f' : a ⟶ b} (r : k) (η θ : f ⟶ f') (g : b ⟶ c),
      (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g

/-- Whiskering on the left commutes with scalars. -/
theorem WhiskerLinear.smul_left (hB : WhiskerLinear B k) {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c}
    (r : k) (η : g ⟶ g') : f ◁ (r • η) = r • f ◁ η := by
  have h0 := hB.1 f (1 : k) (0 : g ⟶ g') 0
  rw [one_smul, one_smul, add_zero, left_eq_add] at h0
  simpa [h0] using hB.1 f r η 0

/-- Whiskering on the right commutes with scalars. -/
theorem WhiskerLinear.smul_right (hB : WhiskerLinear B k) {a b c : B} {f f' : a ⟶ b} (r : k)
    (η : f ⟶ f') (g : b ⟶ c) : (r • η) ▷ g = r • η ▷ g := by
  have h0 := hB.2 (1 : k) (0 : f ⟶ f') 0 g
  rw [one_smul, one_smul, add_zero, left_eq_add] at h0
  simpa [h0] using hB.2 r η 0 g

/-- Conjugation along adjunctions as a linear map, when whiskering is linear. -/
def conjLinear (hB : WhiskerLinear B k)
    {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : Bicategory.Adjunction l₁ r₁)
    (adj₂ : Bicategory.Adjunction l₂ r₂) : (l₂ ⟶ l₁) →ₗ[k] (r₁ ⟶ r₂) :=
  have h (r : k) (φ ψ : l₂ ⟶ l₁) : conjugateEquiv adj₁ adj₂ (r • φ + ψ) =
      r • conjugateEquiv adj₁ adj₂ φ + conjugateEquiv adj₁ adj₂ ψ := by
    simp only [conjugateEquiv_apply', hB.1, hB.2, Preadditive.add_comp, Preadditive.comp_add,
      Linear.smul_comp, Linear.comp_smul]
  { toFun := conjugateEquiv adj₁ adj₂
    map_add' φ ψ := by simpa using h 1 φ ψ
    map_smul' r φ := by
      have h0 := h 1 0 0
      rw [one_smul, one_smul, add_zero, left_eq_add] at h0
      simpa [h0] using h r φ 0 }

variable {a b : B} {l : a ⟶ b} {r : b ⟶ a} (adj : Bicategory.Adjunction l r)

/-- Conjugation respects differences. -/
theorem conjEnd_sub (hB : WhiskerLinear B k) (x y : End l) :
    conjEnd adj (x - y) = conjEnd adj x - conjEnd adj y :=
  map_sub (conjLinear hB adj adj) x y

/-- Conjugation carries a polynomial in two commuting endomorphisms to the same polynomial in their
conjugates. -/
theorem conjEnd_evalTwo (hB : WhiskerLinear B k) (p : MvPolynomial (Fin 2) k) {x y : End l}
    (hxy : Commute x y) :
    conjEnd adj (KLRAlgebra.evalTwo p 1 x y) =
      KLRAlgebra.evalTwo p 1 (conjEnd adj x) (conjEnd adj y) := by
  refine (map_sum (conjLinear hB adj adj) _ _).trans (Finset.sum_congr rfl fun m _ => ?_)
  refine (map_smul (conjLinear hB adj adj) _ _).trans (congrArg _ ?_)
  show conjEnd adj (1 * x ^ m 0 * y ^ m 1) = _
  rw [one_mul, one_mul, conjEnd_mul, conjEnd_pow, conjEnd_pow,
    ((commute_conjEnd adj hxy).pow_pow _ _).eq]

/-- Conjugation carries the divided difference of a polynomial in three commuting endomorphisms to
that in their conjugates. -/
theorem conjEnd_divDiff (hB : WhiskerLinear B k) (p : MvPolynomial (Fin 2) k) {x y z : End l}
    (hxy : Commute x y) (hxz : Commute x z) (hyz : Commute y z) :
    conjEnd adj (KLRAlgebra.divDiff p 1 x y z) =
      KLRAlgebra.divDiff p 1 (conjEnd adj x) (conjEnd adj y) (conjEnd adj z) := by
  refine (map_sum (conjLinear hB adj adj) _ _).trans (Finset.sum_congr rfl fun m _ => ?_)
  refine (map_smul (conjLinear hB adj adj) _ _).trans (congrArg _ ?_)
  refine (map_sum (conjLinear hB adj adj) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  show conjEnd adj (1 * x ^ j * z ^ (m 0 - 1 - j) * y ^ m 1) = _
  rw [one_mul, one_mul, conjEnd_mul, conjEnd_mul, conjEnd_pow, conjEnd_pow, conjEnd_pow,
    ((commute_conjEnd adj hxz).pow_pow _ _).eq]
  exact (((commute_conjEnd adj hyz).pow_pow _ _).mul_right
    ((commute_conjEnd adj hxy).symm.pow_pow _ _)).eq

end Conjugates

section ThreeStrands

variable {B : Type*} [Bicategory B]

/-- The conjugate of the inverse of an associator is the inverse of an associator. -/
theorem conjugateEquiv_associator_inv {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
    (adj₁ : Bicategory.Adjunction l₁ r₁) {l₂ : b ⟶ c} {r₂ : c ⟶ b}
    (adj₂ : Bicategory.Adjunction l₂ r₂) {l₃ : c ⟶ d} {r₃ : d ⟶ c}
    (adj₃ : Bicategory.Adjunction l₃ r₃) :
    conjugateEquiv ((adj₁.comp adj₂).comp adj₃) (adj₁.comp (adj₂.comp adj₃)) (α_ _ _ _).inv =
      (α_ _ _ _).inv := by
  rw [← cancel_mono (α_ r₃ r₂ r₁).hom, Iso.inv_hom_id,
    ← conjugateEquiv_associator_hom adj₁ adj₂ adj₃, conjugateEquiv_comp, Iso.hom_inv_id,
    conjugateEquiv_id]

/-- The conjugate of a composite that crosses the last two, the first two and the last two of three
strands. -/
theorem conj_crossings {o a b c d e m : B} {f₁ : o ⟶ a} {g₁ : a ⟶ b} {h₁ : b ⟶ m} {g₂ : a ⟶ c}
    {h₂ : c ⟶ m} {f₂ : o ⟶ d} {k₂ : d ⟶ c} {k₃ : d ⟶ e} {h₃ : e ⟶ m}
    {f₁' : a ⟶ o} {g₁' : b ⟶ a} {h₁' : m ⟶ b} {g₂' : c ⟶ a} {h₂' : m ⟶ c} {f₂' : d ⟶ o}
    {k₂' : c ⟶ d} {k₃' : e ⟶ d} {h₃' : m ⟶ e} (F₁ : Bicategory.Adjunction f₁ f₁')
    (G₁ : Bicategory.Adjunction g₁ g₁') (H₁ : Bicategory.Adjunction h₁ h₁')
    (G₂ : Bicategory.Adjunction g₂ g₂') (H₂ : Bicategory.Adjunction h₂ h₂')
    (F₂ : Bicategory.Adjunction f₂ f₂') (K₂ : Bicategory.Adjunction k₂ k₂')
    (K₃ : Bicategory.Adjunction k₃ k₃') (H₃ : Bicategory.Adjunction h₃ h₃')
    (φ₁ : g₁ ≫ h₁ ⟶ g₂ ≫ h₂) (φ₂ : f₁ ≫ g₂ ⟶ f₂ ≫ k₂) (φ₃ : k₂ ≫ h₂ ⟶ k₃ ≫ h₃) :
    conjugateEquiv (F₂.comp (K₃.comp H₃)) (F₁.comp (G₁.comp H₁))
        (f₁ ◁ φ₁ ≫ (α_ _ _ _).inv ≫ φ₂ ▷ h₂ ≫ (α_ _ _ _).hom ≫ f₂ ◁ φ₃) =
      conjugateEquiv (K₃.comp H₃) (K₂.comp H₂) φ₃ ▷ f₂' ≫ (α_ _ _ _).hom ≫
        h₂' ◁ conjugateEquiv (F₂.comp K₂) (F₁.comp G₂) φ₂ ≫ (α_ _ _ _).inv ≫
          conjugateEquiv (G₂.comp H₂) (G₁.comp H₁) φ₁ ▷ f₁' := by
  rw [← conjugateEquiv_whiskerLeft F₂, ← conjugateEquiv_whiskerLeft F₁,
    ← conjugateEquiv_whiskerRight (F₂.comp K₂) (F₁.comp G₂) H₂,
    ← conjugateEquiv_associator_hom F₂ K₂ H₂, ← conjugateEquiv_associator_inv F₁ G₂ H₂]
  simp only [conjugateEquiv_comp, Category.assoc]

/-- The conjugate of a composite that crosses the first two, the last two and the first two of three
strands. -/
theorem conj_crossings' {o a b d e m p : B} {f₁ : o ⟶ a} {g₁ : a ⟶ b} {h₁ : b ⟶ m} {f : o ⟶ p}
    {g : p ⟶ b} {g₀ : p ⟶ e} {f₂ : o ⟶ d} {k₃ : d ⟶ e} {h₃ : e ⟶ m}
    {f₁' : a ⟶ o} {g₁' : b ⟶ a} {h₁' : m ⟶ b} {f' : p ⟶ o} {g' : b ⟶ p} {g₀' : e ⟶ p}
    {f₂' : d ⟶ o} {k₃' : e ⟶ d} {h₃' : m ⟶ e} (F₁ : Bicategory.Adjunction f₁ f₁')
    (G₁ : Bicategory.Adjunction g₁ g₁') (H₁ : Bicategory.Adjunction h₁ h₁')
    (F : Bicategory.Adjunction f f') (G : Bicategory.Adjunction g g')
    (G₀ : Bicategory.Adjunction g₀ g₀') (F₂ : Bicategory.Adjunction f₂ f₂')
    (K₃ : Bicategory.Adjunction k₃ k₃') (H₃ : Bicategory.Adjunction h₃ h₃')
    (ψ₁ : f₁ ≫ g₁ ⟶ f ≫ g) (ψ₂ : g ≫ h₁ ⟶ g₀ ≫ h₃) (ψ₃ : f ≫ g₀ ⟶ f₂ ≫ k₃) :
    conjugateEquiv (F₂.comp (K₃.comp H₃)) (F₁.comp (G₁.comp H₁))
        ((α_ _ _ _).inv ≫ ψ₁ ▷ h₁ ≫ (α_ _ _ _).hom ≫ f ◁ ψ₂ ≫ (α_ _ _ _).inv ≫ ψ₃ ▷ h₃ ≫
          (α_ _ _ _).hom) =
      (α_ _ _ _).hom ≫ h₃' ◁ conjugateEquiv (F₂.comp K₃) (F.comp G₀) ψ₃ ≫ (α_ _ _ _).inv ≫
        conjugateEquiv (G₀.comp H₃) (G.comp H₁) ψ₂ ▷ f' ≫ (α_ _ _ _).hom ≫
          h₁' ◁ conjugateEquiv (F.comp G) (F₁.comp G₁) ψ₁ ≫ (α_ _ _ _).inv := by
  rw [← conjugateEquiv_whiskerRight (F₂.comp K₃) (F.comp G₀) H₃, ← conjugateEquiv_whiskerLeft F,
    ← conjugateEquiv_whiskerRight (F.comp G) (F₁.comp G₁) H₁,
    ← conjugateEquiv_associator_hom F₂ K₃ H₃, ← conjugateEquiv_associator_inv F G₀ H₃,
    ← conjugateEquiv_associator_hom F G H₁, ← conjugateEquiv_associator_inv F₁ G₁ H₁]
  simp only [conjugateEquiv_comp, Category.assoc]

end ThreeStrands

section Strands

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  (R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X))))

/-- The strand `E_i` from the weight `λ` to the weight `μ`. -/
abbrev upTo (i : I) {lam mu : X} (hw : mu - α i = lam) :
    (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu :=
  homMk [(1, i)] (by subst hw; simp [wordAct, act])

/-- The strand `F_i` from the weight `μ` to the weight `λ`. -/
abbrev downTo (i : I) {lam mu : X} (hw : mu - α i = lam) :
    (PresentedBicategory.mk mu : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk lam :=
  homMk [(-1, i)] (by subst hw; simp [wordAct, act, sub_eq_add_neg])

variable {R}

/-- The strand `F_i` is right adjoint to the strand `E_i`, with the unit `η` and the counit `ε`. -/
noncomputable def adjTo {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) {lam mu : X} (hw : mu - α i = lam) :
    Bicategory.Adjunction (upTo R i hw) (downTo R i hw) where
  unit := cell _ _ (gen k α lam [] (Gen.unit i) []) (id (gen_unit_mem_cells lam [] i []))
  counit := cell _ _ (gen k α mu [] (Gen.counit i) []) (id (gen_counit_mem_cells mu [] i []))
  left_triangle := by
    obtain rfl := sub_eq_iff_eq_add.1 hw
    have h := left_triangle (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hR i lam
    rw [Presented.unit_eq_cell, Presented.counit_eq_cell] at h
    exact h
  right_triangle := by
    obtain rfl := sub_eq_iff_eq_add.1 hw
    have h := right_triangle (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hR i lam
    rw [Presented.unit_eq_cell, Presented.counit_eq_cell] at h
    exact h

/-- The dot on a strand `E_i`. -/
noncomputable def dotTo (i : I) {lam mu : X} (hw : mu - α i = lam) : upTo R i hw ⟶ upTo R i hw :=
  cell _ _ (gen k α lam [] (Gen.dot i) []) (id (gen_dot_mem_cells lam [] i []))

/-- The crossing from `E_i E_j` to `E_j E_i`. -/
noncomputable def crossTo (i j : I) {lam a b mu : X} (h₁ : a - α j = lam) (h₂ : mu - α i = a)
    (h₃ : b - α i = lam) (h₄ : mu - α j = b) :
    upTo R j h₁ ≫ upTo R i h₂ ⟶ upTo R i h₃ ≫ upTo R j h₄ :=
  cell _ _ (gen k α lam [] (Gen.cross i j) []) (id (gen_cross_mem_cells lam [] i j []))

/-- The class of a diagram followed by an equality of 1-morphisms is the class of the diagram. -/
theorem cell_comp_eqToHom {X : Type*} {L : Type*} {G : Type*} {k : Type*} [CommRing k]
    {act : L → X → X} {reg : G → X} {dom cod : G → List L}
    {R : X → List L → List L → Set (PreCell k L G)}
    {a b : PresentedBicategory k act reg dom cod R} {f g g' : a ⟶ b} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) (e : g = g') :
    cell f g m hm ≫ eqToHom e = cell f g' m (e ▸ hm) := by
  subst e
  exact Category.comp_id _

/-- The crossing of strands between named weights is the generating crossing. -/
theorem crossTo_eq (i j : I) (lam : X) (hw : lam + α j + α i - α j = lam + α i) :
    crossTo (R := R) i j (add_sub_cancel_right lam (α j)) (add_sub_cancel_right (lam + α j) (α i))
        (add_sub_cancel_right lam (α i)) hw =
      Presented.cross i j lam ≫ eqToHom (Subtype.ext (congrArg (· ++ [((1 : ℤˣ), j), (1, i)])
        (PresentedBicategory.eqToHom_val _))) := by
  rw [Presented.cross_eq_cell, cell_comp_eqToHom]
  rfl

omit [AddCommGroup X] in
/-- A polynomial in the classes of two commuting diagrams is the class of the polynomial. -/
theorem evalTwo_cell {L G : Type*} {act : L → X → X} {reg : G → X} {dom cod : G → List L}
    {R : X → List L → List L → Set (PreCell k L G)}
    {a b : PresentedBicategory k act reg dom cod R} {f : a ⟶ b} (p : MvPolynomial (Fin 2) k)
    {m n : PreCell k L G} (hm : m ∈ cells k act reg dom cod a.as f.1 f.1)
    (hn : n ∈ cells k act reg dom cod a.as f.1 f.1)
    (h : Commute (End.of (cell f f m hm)) (End.of (cell f f n hn))) :
    ∃ hp, KLRAlgebra.evalTwo p 1 (End.of (cell f f m hm)) (End.of (cell f f n hn)) =
      End.of (cell f f (KLRAlgebra.evalTwo p 1 m n) hp) := by
  have hc (i j : ℕ) := (h.pow_pow i j).eq
  simp only [KLRAlgebra.evalTwo, one_mul, hc]
  simp only [End.mul_def, cell_pow, cell_comp_cell]
  exact ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (mul_mem_cells (pow_mem_cells hm _) (pow_mem_cells hn _)), sum_smul_cell _ _ _ _⟩

/-- The quadratic relation on `E_i E_j`. -/
theorem crossTo_comp_crossTo {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i j : I) {lam a b mu : X}
    (h₁ : a - α j = lam) (h₂ : mu - α i = a) (h₃ : b - α i = lam) (h₄ : mu - α j = b) :
    End.of (crossTo (R := R) i j h₁ h₂ h₃ h₄ ≫ crossTo j i h₃ h₄ h₁ h₂) =
      KLRAlgebra.evalTwo (Q j i) 1 (End.of (dotTo j h₁ ▷ upTo R i h₂))
        (End.of (upTo R j h₁ ◁ dotTo i h₂)) := by
  have hc : Commute (End.of (dotTo j h₁ ▷ upTo R i h₂)) (End.of (upTo R j h₁ ◁ dotTo i h₂)) :=
    whisker_exchange (dotTo j h₁) (dotTo i h₂)
  obtain rfl := sub_eq_iff_eq_add.1 h₁
  have hmem := coreRel_mem_ideal (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hR
    (lam := lam) (x := [(1, i), (1, j)]) (y := [(1, i), (1, j)])
    (ρ := gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] -
      KLRAlgebra.evalTwo (Q j i) 1 (gen k α lam [(1, i)] (Gen.dot j) [])
        (gen k α lam [] (Gen.dot i) [(1, j)]))
    (Or.inl ⟨i, j, rfl, rfl, rfl⟩)
  simp only [dotTo, crossTo, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell] at hc ⊢
  obtain ⟨hp, e⟩ := evalTwo_cell (Q j i) _ _ hc
  rw [e]
  refine cell_eq_cell_iff.2 ?_
  simpa [gen, wordAct, act] using hmem

/-- A dot on `E_i` slides through the crossing of `E_i E_j` for `i ≠ j`. -/
theorem dotTo_comp_crossTo {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) {i j : I} (hij : i ≠ j) {lam a b mu : X}
    (h₁ : a - α j = lam) (h₂ : mu - α i = a) (h₃ : b - α i = lam) (h₄ : mu - α j = b) :
    upTo R j h₁ ◁ dotTo i h₂ ≫ crossTo i j h₁ h₂ h₃ h₄ =
      crossTo i j h₁ h₂ h₃ h₄ ≫ dotTo i h₃ ▷ upTo R j h₄ := by
  obtain rfl := sub_eq_iff_eq_add.1 h₁
  have hmem := coreRel_mem_ideal (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hR
    (lam := lam) (x := [(1, i), (1, j)]) (y := [(1, j), (1, i)])
    (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))
  simp only [dotTo, crossTo, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell]
  refine cell_eq_cell_iff.2 ?_
  simpa [gen, wordAct, act] using hmem

/-- A dot on `E_j` slides through the crossing of `E_i E_j` for `i ≠ j`. -/
theorem dotTo_comp_crossTo' {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) {i j : I} (hij : i ≠ j) {lam a b mu : X}
    (h₁ : a - α j = lam) (h₂ : mu - α i = a) (h₃ : b - α i = lam) (h₄ : mu - α j = b) :
    dotTo j h₁ ▷ upTo R i h₂ ≫ crossTo i j h₁ h₂ h₃ h₄ =
      crossTo i j h₁ h₂ h₃ h₄ ≫ upTo R i h₃ ◁ dotTo j h₄ := by
  obtain rfl := sub_eq_iff_eq_add.1 h₃
  have hmem := coreRel_mem_ideal (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hR
    (lam := lam) (x := [(1, i), (1, j)]) (y := [(1, j), (1, i)])
    (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))
  simp only [dotTo, crossTo, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell]
  refine cell_eq_cell_iff.2 ?_
  simpa [gen, wordAct, act] using hmem

/-- The first nil Hecke relation. -/
theorem dotTo_comp_crossTo_self {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) {lam a mu : X}
    (h₁ : a - α i = lam) (h₂ : mu - α i = a) :
    upTo R i h₁ ◁ dotTo i h₂ ≫ crossTo i i h₁ h₂ h₁ h₂ -
      crossTo i i h₁ h₂ h₁ h₂ ≫ dotTo i h₁ ▷ upTo R i h₂ = 𝟙 _ := by
  obtain rfl := sub_eq_iff_eq_add.1 h₁
  have hmem := coreRel_mem_ideal (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hR
    (lam := lam) (x := [(1, i), (1, i)]) (y := [(1, i), (1, i)])
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))
  simp only [dotTo, crossTo, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell, ← cell_sub,
    id_eq_cell]
  refine cell_eq_cell_iff.2 ?_
  simpa [gen, wordAct, act] using hmem

/-- The second nil Hecke relation. -/
theorem dotTo_comp_crossTo_self' {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) {lam a mu : X}
    (h₁ : a - α i = lam) (h₂ : mu - α i = a) :
    dotTo i h₁ ▷ upTo R i h₂ ≫ crossTo i i h₁ h₂ h₁ h₂ -
      crossTo i i h₁ h₂ h₁ h₂ ≫ upTo R i h₁ ◁ dotTo i h₂ = -𝟙 _ := by
  obtain rfl := sub_eq_iff_eq_add.1 h₁
  have hmem := coreRel_mem_ideal (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hR
    (lam := lam) (x := [(1, i), (1, i)]) (y := [(1, i), (1, i)])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))
  rw [eq_neg_iff_add_eq_zero]
  simp only [dotTo, crossTo, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell, ← cell_sub,
    id_eq_cell, ← cell_add, cell_eq_zero_iff]
  simpa [gen, wordAct, act] using hmem

section Three

variable {i j l : I} {o wi wj wl wij wil wjl m : X}

/-- The braid relation for `i ≠ l`. -/
theorem crossTo_braid {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hil : i ≠ l)
    (i₀ : wi - α i = o) (j₀ : wj - α j = o) (l₀ : wl - α l = o) (ij : wij - α j = wi)
    (ji : wij - α i = wj) (il : wil - α l = wi) (li : wil - α i = wl) (jl : wjl - α l = wj)
    (lj : wjl - α j = wl) (i₁ : m - α i = wjl) (j₁ : m - α j = wil) (l₁ : m - α l = wij) :
    upTo R l l₀ ◁ crossTo i j lj i₁ li j₁ ≫ (α_ _ _ _).inv ≫ crossTo i l l₀ li i₀ il ▷ upTo R j j₁ ≫
        (α_ _ _ _).hom ≫ upTo R i i₀ ◁ crossTo j l il j₁ ij l₁ =
      (α_ _ _ _).inv ≫ crossTo j l l₀ lj j₀ jl ▷ upTo R i i₁ ≫ (α_ _ _ _).hom ≫
        upTo R j j₀ ◁ crossTo i l jl i₁ ji l₁ ≫ (α_ _ _ _).inv ≫
          crossTo i j j₀ ji i₀ ij ▷ upTo R l l₁ ≫ (α_ _ _ _).hom := by
  obtain rfl := sub_eq_iff_eq_add.1 i₀
  obtain rfl := sub_eq_iff_eq_add.1 j₀
  obtain rfl := sub_eq_iff_eq_add.1 l₀
  have hmem := coreRel_mem_ideal (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hR
    (lam := o) (x := [(1, i), (1, j), (1, l)]) (y := [(1, l), (1, j), (1, i)])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, hil, rfl, rfl, rfl⟩))))))
  simp only [crossTo, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell, associator_hom_eq_cell,
    associator_inv_eq_cell]
  refine cell_eq_cell_iff.2 ?_
  simpa [gen, wordAct, act, mul_assoc] using hmem

omit [AddCommGroup X] in
/-- A divided difference in the classes of three commuting diagrams is the class of the divided
difference. -/
theorem divDiff_cell {L G : Type*} {act : L → X → X} {reg : G → X} {dom cod : G → List L}
    {R : X → List L → List L → Set (PreCell k L G)}
    {a b : PresentedBicategory k act reg dom cod R} {f : a ⟶ b} (p : MvPolynomial (Fin 2) k)
    {m n r : PreCell k L G} (hm : m ∈ cells k act reg dom cod a.as f.1 f.1)
    (hn : n ∈ cells k act reg dom cod a.as f.1 f.1)
    (hr : r ∈ cells k act reg dom cod a.as f.1 f.1)
    (hmn : Commute (End.of (cell f f m hm)) (End.of (cell f f n hn)))
    (hmr : Commute (End.of (cell f f m hm)) (End.of (cell f f r hr)))
    (hnr : Commute (End.of (cell f f n hn)) (End.of (cell f f r hr))) :
    ∃ hp, KLRAlgebra.divDiff p 1 (End.of (cell f f m hm)) (End.of (cell f f n hn))
        (End.of (cell f f r hr)) =
      End.of (cell f f (KLRAlgebra.divDiff p 1 m n r) hp) := by
  have hc (i j q : ℕ) : End.of (cell f f m hm) ^ i * End.of (cell f f r hr) ^ j *
      End.of (cell f f n hn) ^ q = End.of (cell f f n hn) ^ q *
        (End.of (cell f f r hr) ^ j * End.of (cell f f m hm) ^ i) := by
    rw [← (hmr.pow_pow i j).eq]
    exact ((hmn.pow_pow _ _).mul_left (hnr.symm.pow_pow _ _)).eq
  have hmem (i j q : ℕ) : m ^ i * r ^ j * n ^ q ∈ cells k act reg dom cod a.as f.1 f.1 :=
    mul_mem_cells (mul_mem_cells (pow_mem_cells hm _) (pow_mem_cells hr _)) (pow_mem_cells hn _)
  simp only [KLRAlgebra.divDiff, one_mul, hc]
  simp only [End.mul_def, cell_pow, cell_comp_cell]
  exact ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
    hmem _ _ _), (Finset.sum_congr rfl fun x _ => congrArg _ (sum_cell _ (fun j =>
      m ^ j * r ^ (x 0 - 1 - j) * n ^ x 1) fun j => hmem j _ _)).trans (sum_smul_cell _ _ _ _)⟩

/-- The braid relation on `E_i E_j E_i`. -/
theorem crossTo_braid_sub {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
    {wii : X} (i₀ : wi - α i = o) (j₀ : wj - α j = o) (ij : wij - α j = wi)
    (ji : wij - α i = wj) (ii : wii - α i = wi) (i₁ : m - α i = wij) (j₁ : m - α j = wii) :
    End.of (upTo R i i₀ ◁ crossTo i j ij i₁ ii j₁ ≫ (α_ _ _ _).inv ≫
        crossTo i i i₀ ii i₀ ii ▷ upTo R j j₁ ≫ (α_ _ _ _).hom ≫
          upTo R i i₀ ◁ crossTo j i ii j₁ ij i₁) -
      End.of ((α_ _ _ _).inv ≫ crossTo j i i₀ ij j₀ ji ▷ upTo R i i₁ ≫ (α_ _ _ _).hom ≫
        upTo R j j₀ ◁ crossTo i i ji i₁ ji i₁ ≫ (α_ _ _ _).inv ≫
          crossTo i j j₀ ji i₀ ij ▷ upTo R i i₁ ≫ (α_ _ _ _).hom) =
      KLRAlgebra.divDiff (Q i j) 1 (End.of (upTo R i i₀ ◁ upTo R j ij ◁ dotTo i i₁))
        (End.of (upTo R i i₀ ◁ dotTo j ij ▷ upTo R i i₁))
        (End.of (dotTo i i₀ ▷ (upTo R j ij ≫ upTo R i i₁))) := by
  have h₁₂ : Commute (End.of (upTo R i i₀ ◁ upTo R j ij ◁ dotTo i i₁))
      (End.of (upTo R i i₀ ◁ dotTo j ij ▷ upTo R i i₁)) := by
    rw [commute_iff_eq, End.mul_def, End.mul_def]
    simp only [← Bicategory.whiskerLeft_comp]
    exact congrArg _ (whisker_exchange _ _).symm
  have h₁₃ : Commute (End.of (upTo R i i₀ ◁ upTo R j ij ◁ dotTo i i₁))
      (End.of (dotTo i i₀ ▷ (upTo R j ij ≫ upTo R i i₁))) := (whisker_exchange _ _).symm
  have h₂₃ : Commute (End.of (upTo R i i₀ ◁ dotTo j ij ▷ upTo R i i₁))
      (End.of (dotTo i i₀ ▷ (upTo R j ij ≫ upTo R i i₁))) := (whisker_exchange _ _).symm
  obtain rfl := sub_eq_iff_eq_add.1 i₀
  obtain rfl := sub_eq_iff_eq_add.1 j₀
  obtain rfl := sub_eq_iff_eq_add.1 ij
  have hmem := coreRel_mem_ideal (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hR
    (lam := o) (x := [(1, i), (1, j), (1, i)]) (y := [(1, i), (1, j), (1, i)])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩)))))))
  simp only [dotTo, crossTo, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell,
    associator_hom_eq_cell, associator_inv_eq_cell] at h₁₂ h₁₃ h₂₃ ⊢
  obtain ⟨hp, e⟩ := divDiff_cell (Q i j) _ _ _ h₁₂ h₁₃ h₂₃
  rw [e]
  refine (cell_sub _ _).symm.trans (cell_eq_cell_iff.2 ?_)
  simpa [gen, wordAct, act, mul_assoc] using hmem

end Three

/-- Multiplying a polynomial by a scalar multiplies its values. -/
theorem evalTwo_smul {A : Type*} [Semiring A] [Algebra k A] (r : k) (p : MvPolynomial (Fin 2) k)
    (e x y : A) : KLRAlgebra.evalTwo (r • p) e x y = r • KLRAlgebra.evalTwo p e x y := by
  rw [KLRAlgebra.evalTwo, KLRAlgebra.evalTwo, Finset.smul_sum]
  refine (Finset.sum_subset MvPolynomial.support_smul fun m _ hm => ?_).trans
    (Finset.sum_congr rfl fun m _ => ?_)
  · rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]
  · rw [MvPolynomial.coeff_smul, smul_smul, smul_eq_mul]

/-- Multiplying a polynomial by a scalar multiplies its divided differences. -/
theorem divDiff_smul {A : Type*} [Semiring A] [Algebra k A] (r : k) (p : MvPolynomial (Fin 2) k)
    (e x y z : A) : KLRAlgebra.divDiff (r • p) e x y z = r • KLRAlgebra.divDiff p e x y z := by
  rw [KLRAlgebra.divDiff, KLRAlgebra.divDiff, Finset.smul_sum]
  refine (Finset.sum_subset MvPolynomial.support_smul fun m _ hm => ?_).trans
    (Finset.sum_congr rfl fun m _ => ?_)
  · rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]
  · rw [MvPolynomial.coeff_smul, smul_smul, smul_eq_mul]

section Down

variable {Q : I → I → MvPolynomial (Fin 2) k}
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (t : I → I → kˣ)

/-- The dot on a strand `F_i`: the mate of the dot on `E_i`. -/
noncomputable def downDot (i : I) {lam mu : X} (hw : mu - α i = lam) :
    downTo R i hw ⟶ downTo R i hw :=
  conjugateEquiv (adjTo hR i hw) (adjTo hR i hw) (dotTo i hw)

/-- The crossing from `F_i F_j` to `F_j F_i`: the mate of the crossing from `E_i E_j` to `E_j E_i`,
divided by `t_ij`. -/
noncomputable def downCross (i j : I) {m b a o : X} (h₁ : m - α j = b) (h₂ : b - α i = o)
    (h₃ : m - α i = a) (h₄ : a - α j = o) :
    downTo R j h₁ ≫ downTo R i h₂ ⟶ downTo R i h₃ ≫ downTo R j h₄ :=
  (((t i j)⁻¹ : kˣ) : k) • conjugateEquiv ((adjTo hR i h₂).comp (adjTo hR j h₁))
    ((adjTo hR j h₄).comp (adjTo hR i h₃)) (crossTo i j h₄ h₃ h₂ h₁)

/-- Between the weights `λ + α_j + α_i` and `λ` the crossing of `F_i F_j` is the mate of the
generating crossing `τ_ij`, divided by `t_ij`. -/
theorem downCross_eq (i j : I) (lam : X)
    (hw : lam + α j + α i - α j = lam + α i) :
    downCross hR t i j hw (add_sub_cancel_right lam (α i))
        (add_sub_cancel_right (lam + α j) (α i)) (add_sub_cancel_right lam (α j)) =
      (((t i j)⁻¹ : kˣ) : k) •
        conjugateEquiv ((adjTo hR i (add_sub_cancel_right lam (α i))).comp (adjTo hR j hw))
          ((adjTo hR j (add_sub_cancel_right lam (α j))).comp
            (adjTo hR i (add_sub_cancel_right (lam + α j) (α i))))
          (Presented.cross i j lam ≫ eqToHom (Subtype.ext (congrArg (· ++ [((1 : ℤˣ), j), (1, i)])
            (PresentedBicategory.eqToHom_val _)))) := by
  exact congrArg (fun φ => (((t i j)⁻¹ : kˣ) : k) •
    conjugateEquiv ((adjTo hR i (add_sub_cancel_right lam (α i))).comp (adjTo hR j hw))
      ((adjTo hR j (add_sub_cancel_right lam (α j))).comp
        (adjTo hR i (add_sub_cancel_right (lam + α j) (α i)))) φ) (crossTo_eq i j lam hw)

/-- The quadratic relation on `F_i F_j`. -/
theorem downCross_comp_downCross (i j : I) {m b a o : X} (h₁ : m - α j = b) (h₂ : b - α i = o)
    (h₃ : m - α i = a) (h₄ : a - α j = o) :
    End.of (downCross hR t i j h₁ h₂ h₃ h₄ ≫ downCross hR t j i h₃ h₄ h₁ h₂) =
      KLRAlgebra.evalTwo ((((t i j)⁻¹ * (t j i)⁻¹ : kˣ) : k) • Q i j) 1
        (End.of (downTo R j h₁ ◁ downDot hR i h₂)) (End.of (downDot hR j h₁ ▷ downTo R i h₂)) := by
  have hB : WhiskerLinear (PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R) k :=
    ⟨PresentedBicategory.whiskerLeft_smul_add, PresentedBicategory.smul_add_whiskerRight⟩
  have hc : Commute (End.of (dotTo i h₂ ▷ upTo R j h₁)) (End.of (upTo R i h₂ ◁ dotTo j h₁)) :=
    whisker_exchange (dotTo i h₂) (dotTo j h₁)
  have key := congrArg (conjEnd ((adjTo hR i h₂).comp (adjTo hR j h₁)))
    (crossTo_comp_crossTo hR j i h₂ h₁ h₄ h₃)
  rw [conjEnd_evalTwo _ hB _ hc] at key
  have e₁ : conjEnd ((adjTo hR i h₂).comp (adjTo hR j h₁)) (End.of (dotTo i h₂ ▷ upTo R j h₁)) =
      End.of (downTo R j h₁ ◁ downDot hR i h₂) :=
    conjugateEquiv_whiskerRight (adjTo hR i h₂) (adjTo hR i h₂) (adjTo hR j h₁) _
  have e₂ : conjEnd ((adjTo hR i h₂).comp (adjTo hR j h₁)) (End.of (upTo R i h₂ ◁ dotTo j h₁)) =
      End.of (downDot hR j h₁ ▷ downTo R i h₂) :=
    conjugateEquiv_whiskerLeft (adjTo hR i h₂) (adjTo hR j h₁) (adjTo hR j h₁) _
  rw [e₁, e₂] at key
  rw [evalTwo_smul, ← key, downCross, downCross, Linear.smul_comp, Linear.comp_smul, smul_smul,
    ← Units.val_mul, conjugateEquiv_comp]
  rfl

/-- A dot on `F_i` slides through the crossing of `F_i F_j` for `i ≠ j`. -/
theorem downDot_comp_downCross {i j : I} (hij : i ≠ j) {m b a o : X} (h₁ : m - α j = b)
    (h₂ : b - α i = o) (h₃ : m - α i = a) (h₄ : a - α j = o) :
    downTo R j h₁ ◁ downDot hR i h₂ ≫ downCross hR t i j h₁ h₂ h₃ h₄ =
      downCross hR t i j h₁ h₂ h₃ h₄ ≫ downDot hR i h₃ ▷ downTo R j h₄ := by
  rw [downCross, Linear.comp_smul, Linear.smul_comp, downDot, downDot,
    ← conjugateEquiv_whiskerRight (adjTo hR i h₂) (adjTo hR i h₂) (adjTo hR j h₁),
    ← conjugateEquiv_whiskerLeft (adjTo hR j h₄) (adjTo hR i h₃) (adjTo hR i h₃),
    conjugateEquiv_comp, conjugateEquiv_comp, dotTo_comp_crossTo hR hij]

/-- A dot on `F_j` slides through the crossing of `F_i F_j` for `i ≠ j`. -/
theorem downDot_comp_downCross' {i j : I} (hij : i ≠ j) {m b a o : X} (h₁ : m - α j = b)
    (h₂ : b - α i = o) (h₃ : m - α i = a) (h₄ : a - α j = o) :
    downDot hR j h₁ ▷ downTo R i h₂ ≫ downCross hR t i j h₁ h₂ h₃ h₄ =
      downCross hR t i j h₁ h₂ h₃ h₄ ≫ downTo R i h₃ ◁ downDot hR j h₄ := by
  rw [downCross, Linear.comp_smul, Linear.smul_comp, downDot, downDot,
    ← conjugateEquiv_whiskerLeft (adjTo hR i h₂) (adjTo hR j h₁) (adjTo hR j h₁),
    ← conjugateEquiv_whiskerRight (adjTo hR j h₄) (adjTo hR j h₄) (adjTo hR i h₃),
    conjugateEquiv_comp, conjugateEquiv_comp, dotTo_comp_crossTo' hR hij]

/-- The nil Hecke relations on `F_i F_i`, with the opposite sign. -/
theorem downDot_comp_downCross_self {i : I} (ht : t i i = 1) {m b o : X} (h₁ : m - α i = b)
    (h₂ : b - α i = o) :
    downTo R i h₁ ◁ downDot hR i h₂ ≫ downCross hR t i i h₁ h₂ h₁ h₂ -
        downCross hR t i i h₁ h₂ h₁ h₂ ≫ downDot hR i h₁ ▷ downTo R i h₂ = -𝟙 _ ∧
      downDot hR i h₁ ▷ downTo R i h₂ ≫ downCross hR t i i h₁ h₂ h₁ h₂ -
        downCross hR t i i h₁ h₂ h₁ h₂ ≫ downTo R i h₁ ◁ downDot hR i h₂ = 𝟙 _ := by
  have hB : WhiskerLinear (PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R) k :=
    ⟨PresentedBicategory.whiskerLeft_smul_add, PresentedBicategory.smul_add_whiskerRight⟩
  let L := conjLinear hB ((adjTo hR i h₂).comp (adjTo hR i h₁))
    ((adjTo hR i h₂).comp (adjTo hR i h₁))
  have k₁ := congrArg L (dotTo_comp_crossTo_self hR i h₂ h₁)
  have k₂ := congrArg L (dotTo_comp_crossTo_self' hR i h₂ h₁)
  rw [map_sub] at k₁ k₂
  rw [map_neg] at k₂
  have hL : ∀ φ, L φ = conjugateEquiv ((adjTo hR i h₂).comp (adjTo hR i h₁))
    ((adjTo hR i h₂).comp (adjTo hR i h₁)) φ := fun _ => rfl
  simp only [hL, ← conjugateEquiv_comp _ ((adjTo hR i h₂).comp (adjTo hR i h₁)) _,
    conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight, conjugateEquiv_id] at k₁ k₂
  simp only [downCross, ht, inv_one, Units.val_one, one_smul]
  exact ⟨(neg_sub _ _).symm.trans (congrArg _ k₁), (neg_sub _ _).symm.trans
    ((congrArg _ k₂).trans (neg_neg _))⟩

section Braid

variable {i j l : I} {o wi wj wl wij wil wjl m : X}

/-- The braid relation on `F_i F_j F_l` for `i ≠ l`. -/
theorem downCross_braid (hil : i ≠ l)
    (i₀ : wi - α i = o) (j₀ : wj - α j = o) (l₀ : wl - α l = o) (ij : wij - α j = wi)
    (ji : wij - α i = wj) (il : wil - α l = wi) (li : wil - α i = wl) (jl : wjl - α l = wj)
    (lj : wjl - α j = wl) (i₁ : m - α i = wjl) (j₁ : m - α j = wil) (l₁ : m - α l = wij) :
    downCross hR t j l l₁ ij j₁ il ▷ downTo R i i₀ ≫ (α_ _ _ _).hom ≫
        downTo R j j₁ ◁ downCross hR t i l il i₀ li l₀ ≫ (α_ _ _ _).inv ≫
          downCross hR t i j j₁ li i₁ lj ▷ downTo R l l₀ =
      (α_ _ _ _).hom ≫ downTo R l l₁ ◁ downCross hR t i j ij i₀ ji j₀ ≫ (α_ _ _ _).inv ≫
        downCross hR t i l l₁ ji i₁ jl ▷ downTo R j j₀ ≫ (α_ _ _ _).hom ≫
          downTo R i i₁ ◁ downCross hR t j l jl j₀ lj l₀ ≫ (α_ _ _ _).inv := by
  have hB : WhiskerLinear (PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R) k :=
    ⟨PresentedBicategory.whiskerLeft_smul_add, PresentedBicategory.smul_add_whiskerRight⟩
  have key := congrArg (conjugateEquiv
    ((adjTo hR i i₀).comp ((adjTo hR j ij).comp (adjTo hR l l₁)))
    ((adjTo hR l l₀).comp ((adjTo hR j lj).comp (adjTo hR i i₁))))
    (crossTo_braid hR hil i₀ j₀ l₀ ij ji il li jl lj i₁ j₁ l₁)
  rw [conj_crossings (adjTo hR l l₀) (adjTo hR j lj) (adjTo hR i i₁) (adjTo hR i li) (adjTo hR j j₁)
      (adjTo hR i i₀) (adjTo hR l il) (adjTo hR j ij) (adjTo hR l l₁),
    conj_crossings' (adjTo hR l l₀) (adjTo hR j lj) (adjTo hR i i₁) (adjTo hR j j₀) (adjTo hR l jl)
      (adjTo hR i ji) (adjTo hR i i₀) (adjTo hR j ij) (adjTo hR l l₁)] at key
  simp only [downCross, hB.smul_left, hB.smul_right, Linear.smul_comp, Linear.comp_smul, smul_smul,
    key]
  congr 1
  ring

/-- The braid relation on `F_i F_j F_i`, with the opposite sign. -/
theorem downCross_braid_sub (ht : t i i = 1) {wii : X} (i₀ : wi - α i = o) (j₀ : wj - α j = o)
    (ij : wij - α j = wi) (ji : wij - α i = wj) (ii : wii - α i = wi) (i₁ : m - α i = wij)
    (j₁ : m - α j = wii) :
    End.of ((α_ _ _ _).hom ≫ downTo R i i₁ ◁ downCross hR t i j ij i₀ ji j₀ ≫ (α_ _ _ _).inv ≫
        downCross hR t i i i₁ ji i₁ ji ▷ downTo R j j₀ ≫ (α_ _ _ _).hom ≫
          downTo R i i₁ ◁ downCross hR t j i ji j₀ ij i₀ ≫ (α_ _ _ _).inv) -
      End.of (downCross hR t j i i₁ ij j₁ ii ▷ downTo R i i₀ ≫ (α_ _ _ _).hom ≫
        downTo R j j₁ ◁ downCross hR t i i ii i₀ ii i₀ ≫ (α_ _ _ _).inv ≫
          downCross hR t i j j₁ ii i₁ ij ▷ downTo R i i₀) =
      -KLRAlgebra.divDiff ((((t i j)⁻¹ * (t j i)⁻¹ : kˣ) : k) • Q i j) 1
        (End.of ((downTo R i i₁ ≫ downTo R j ij) ◁ downDot hR i i₀))
        (End.of ((downTo R i i₁ ◁ downDot hR j ij) ▷ downTo R i i₀))
        (End.of ((downDot hR i i₁ ▷ downTo R j ij) ▷ downTo R i i₀)) := by
  have hB : WhiskerLinear (PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R) k :=
    ⟨PresentedBicategory.whiskerLeft_smul_add, PresentedBicategory.smul_add_whiskerRight⟩
  have h₁₂ : Commute (End.of (upTo R i i₀ ◁ upTo R j ij ◁ dotTo i i₁))
      (End.of (upTo R i i₀ ◁ dotTo j ij ▷ upTo R i i₁)) := by
    rw [commute_iff_eq, End.mul_def, End.mul_def]
    simp only [← Bicategory.whiskerLeft_comp]
    exact congrArg _ (whisker_exchange _ _).symm
  have h₁₃ : Commute (End.of (upTo R i i₀ ◁ upTo R j ij ◁ dotTo i i₁))
      (End.of (dotTo i i₀ ▷ (upTo R j ij ≫ upTo R i i₁))) := (whisker_exchange _ _).symm
  have h₂₃ : Commute (End.of (upTo R i i₀ ◁ dotTo j ij ▷ upTo R i i₁))
      (End.of (dotTo i i₀ ▷ (upTo R j ij ≫ upTo R i i₁))) := (whisker_exchange _ _).symm
  let A := (adjTo hR i i₀).comp ((adjTo hR j ij).comp (adjTo hR i i₁))
  have key := congrArg (conjEnd A) (crossTo_braid_sub hR i₀ j₀ ij ji ii i₁ j₁)
  have e₁ : conjEnd A (End.of (upTo R i i₀ ◁ upTo R j ij ◁ dotTo i i₁)) =
      End.of ((downDot hR i i₁ ▷ downTo R j ij) ▷ downTo R i i₀) :=
    (conjugateEquiv_whiskerLeft (adjTo hR i i₀) ((adjTo hR j ij).comp (adjTo hR i i₁))
      ((adjTo hR j ij).comp (adjTo hR i i₁)) _).trans
      (congrArg (· ▷ downTo R i i₀) (conjugateEquiv_whiskerLeft (adjTo hR j ij) _ _ _))
  have e₂ : conjEnd A (End.of (upTo R i i₀ ◁ dotTo j ij ▷ upTo R i i₁)) =
      End.of ((downTo R i i₁ ◁ downDot hR j ij) ▷ downTo R i i₀) :=
    (conjugateEquiv_whiskerLeft (adjTo hR i i₀) ((adjTo hR j ij).comp (adjTo hR i i₁))
      ((adjTo hR j ij).comp (adjTo hR i i₁)) _).trans
      (congrArg (· ▷ downTo R i i₀) (conjugateEquiv_whiskerRight _ _ (adjTo hR i i₁) _))
  have e₃ : conjEnd A (End.of (dotTo i i₀ ▷ (upTo R j ij ≫ upTo R i i₁))) =
      End.of ((downTo R i i₁ ≫ downTo R j ij) ◁ downDot hR i i₀) :=
    conjugateEquiv_whiskerRight _ _ ((adjTo hR j ij).comp (adjTo hR i i₁)) _
  have hc := (commute_conjEnd A h₁₃).symm
  rw [e₁, e₃] at hc
  rw [conjEnd_sub A hB, conjEnd_divDiff A hB (Q i j) h₁₂ h₁₃ h₂₃, e₁, e₂, e₃,
    ← KLRAlgebra.divDiff_comm _ _ _ hc] at key
  have k₁ := conj_crossings (adjTo hR i i₀) (adjTo hR j ij) (adjTo hR i i₁) (adjTo hR i ii)
    (adjTo hR j j₁) (adjTo hR i i₀) (adjTo hR i ii) (adjTo hR j ij) (adjTo hR i i₁)
    (crossTo i j ij i₁ ii j₁) (crossTo i i i₀ ii i₀ ii) (crossTo j i ii j₁ ij i₁)
  have k₂ := conj_crossings' (adjTo hR i i₀) (adjTo hR j ij) (adjTo hR i i₁) (adjTo hR j j₀)
    (adjTo hR i ji) (adjTo hR i ji) (adjTo hR i i₀) (adjTo hR j ij) (adjTo hR i i₁)
    (crossTo j i i₀ ij j₀ ji) (crossTo i i ji i₁ ji i₁) (crossTo i j j₀ ji i₀ ij)
  rw [divDiff_smul, ← key, smul_sub, neg_sub]
  simp only [downCross, hB.smul_left, hB.smul_right, Linear.smul_comp, Linear.comp_smul, smul_smul,
    ht, inv_one, Units.val_one, mul_one, ← Units.val_mul, ← k₁, ← k₂]
  rw [mul_comm (t j i)⁻¹ (t i j)⁻¹]
  rfl

end Braid

end Down

end Strands

end KacMoody.Sanity
