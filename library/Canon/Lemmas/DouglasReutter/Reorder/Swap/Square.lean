/-
Squares between two exchanged 1-morphisms.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Pentagon
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Tetrahedron
import Canon.Lemmas.DouglasReutter.Reorder.Swap.TensorMate

/-!
# Bent mates of squares

A square on two 1-morphisms out of `A □ X` and `A □ X'` becomes, by its mate and the slide
through the fold of `A#`, a square on their bent adjoints.  The exchange of a tetrahedron is of
this form.  Tensoring on the right commutes with the passage and it takes interchangers to
inverse interchangers.

## Main definitions

* `DouglasReutter.Reorder.bendSquare`, `coBendSquare`: the bent mates in the two directions.

## Main results

* `DouglasReutter.Reorder.swapPos_eq_bendSquare`, `swapNeg_eq_coBendSquare`: the exchanges of
  tetrahedra as bent mates.
* `DouglasReutter.Reorder.bendSquare_tensorRight`, `coBendSquare_tensorRight`: bent mates of
  tensored squares.
* `DouglasReutter.Reorder.bendSquare_interchange`, `coBendSquare_interchange`: bent mates of
  interchangers.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : Pivotal P)

omit [Bicategory.Strict B] in
/-- Four 2-morphisms composed along equalities, on both sides of a comparison. -/
theorem four_cells_heq {x y x' y' : B} (hx : x = x') (hy : y = y')
    {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : x ⟶ y} {n₀ n₁ m₁ n₂ m₂ n₃ m₃ n₄ m₄ n₅ : x' ⟶ y'}
    (e₁ : q₁ = p₂) (e₂ : q₂ = p₃) (e₃ : q₃ = p₄) (d₀ : n₀ = n₁) (d₁ : m₁ = n₂) (d₂ : m₂ = n₃)
    (d₃ : m₃ = n₄) (d₄ : m₄ = n₅)
    {F₁ : p₁ ⟶ q₁} {F₂ : p₂ ⟶ q₂} {F₃ : p₃ ⟶ q₃} {F₄ : p₄ ⟶ q₄} {G₁ : n₁ ⟶ m₁} {G₂ : n₂ ⟶ m₂}
    {G₃ : n₃ ⟶ m₃} {G₄ : n₄ ⟶ m₄} (h₁ : HEq p₁ n₁) (h₂ : HEq q₁ m₁) (h₃ : HEq q₂ m₂)
    (h₄ : HEq q₃ m₃) (h₅ : HEq q₄ m₄) (k₁ : HEq F₁ G₁) (k₂ : HEq F₂ G₂) (k₃ : HEq F₃ G₃)
    (k₄ : HEq F₄ G₄) :
    HEq (F₁ ≫ eqToHom e₁ ≫ F₂ ≫ eqToHom e₂ ≫ F₃ ≫ eqToHom e₃ ≫ F₄)
      (eqToHom d₀ ≫ G₁ ≫ eqToHom d₁ ≫ G₂ ≫ eqToHom d₂ ≫ G₃ ≫ eqToHom d₃ ≫ G₄ ≫
        eqToHom d₄) := by
  subst hx hy e₁ e₂ e₃ d₀ d₁ d₂ d₃ d₄
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  obtain rfl := eq_of_heq h₅
  simp [eq_of_heq k₁, eq_of_heq k₂, eq_of_heq k₃, eq_of_heq k₄]

omit [Bicategory.Strict B] in
/-- Four 2-morphisms composed along equalities, without equalities at the two ends. -/
theorem four_cells_heq₀ {x y x' y' : B} (hx : x = x') (hy : y = y')
    {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : x ⟶ y} {n₁ m₁ n₂ m₂ n₃ m₃ n₄ m₄ : x' ⟶ y'}
    (e₁ : q₁ = p₂) (e₂ : q₂ = p₃) (e₃ : q₃ = p₄) (d₁ : m₁ = n₂) (d₂ : m₂ = n₃) (d₃ : m₃ = n₄)
    {F₁ : p₁ ⟶ q₁} {F₂ : p₂ ⟶ q₂} {F₃ : p₃ ⟶ q₃} {F₄ : p₄ ⟶ q₄} {G₁ : n₁ ⟶ m₁} {G₂ : n₂ ⟶ m₂}
    {G₃ : n₃ ⟶ m₃} {G₄ : n₄ ⟶ m₄} (h₁ : HEq p₁ n₁) (h₂ : HEq q₁ m₁) (h₃ : HEq q₂ m₂)
    (h₄ : HEq q₃ m₃) (h₅ : HEq q₄ m₄) (k₁ : HEq F₁ G₁) (k₂ : HEq F₂ G₂) (k₃ : HEq F₃ G₃)
    (k₄ : HEq F₄ G₄) :
    HEq (F₁ ≫ eqToHom e₁ ≫ F₂ ≫ eqToHom e₂ ≫ F₃ ≫ eqToHom e₃ ≫ F₄)
      (G₁ ≫ eqToHom d₁ ≫ G₂ ≫ eqToHom d₂ ≫ G₃ ≫ eqToHom d₃ ≫ G₄) := by
  simpa using four_cells_heq hx hy e₁ e₂ e₃ rfl d₁ d₂ d₃ rfl h₁ h₂ h₃ h₄ h₅ k₁ k₂ k₃ k₄

/-- The isomorphism of an exchanged 1-morphism, with the bend as a composite. -/
abbrev triIso {A X Y : B} {n : M.tensorObj A X ⟶ Y} {G : M.tensorObj (S.dualObj A) Y ⟶ X}
    (ν : SwapIso S n G) : G ≅ (M.tensorLeft (S.dualObj A)).obj (P.dual n) ≫ swapFold S A X :=
  ν

variable {a X X' Y Y' : B} {n : M.tensorObj a X ⟶ Y} {m : M.tensorObj a X' ⟶ Y'}
  {G : M.tensorObj (S.dualObj a) Y ⟶ X} {G' : M.tensorObj (S.dualObj a) Y' ⟶ X'}

/-- The bent mate of a square. -/
def bendSquare (ν : SwapIso S n G) (ν' : SwapIso S m G') (r : X ⟶ X') (p : Y ⟶ Y')
    (x : (M.tensorLeft a).obj r ≫ m ⟶ n ≫ p) :
    G ≫ r ⟶ (M.tensorLeft (S.dualObj a)).obj p ≫ G' :=
  𝟙 (G ≫ r) ⊗≫ (triIso S ν).hom ▷ r ⊗≫
    (M.tensorLeft (S.dualObj a)).obj (P.dual n) ◁ (foldSlide S a r).inv ⊗≫
    tensorLeftCell (S.dualObj a) (mate P.toPlanarPivotal x) ▷ swapFold S a X' ⊗≫
    (M.tensorLeft (S.dualObj a)).obj p ◁ (triIso S ν').inv

/-- The bent mate of a square in the opposite direction. -/
def coBendSquare (ν : SwapIso S n G) (ν' : SwapIso S m G') (r : X ⟶ X') (p : Y ⟶ Y')
    (y : n ≫ p ⟶ (M.tensorLeft a).obj r ≫ m) :
    (M.tensorLeft (S.dualObj a)).obj p ≫ G' ⟶ G ≫ r :=
  𝟙 ((M.tensorLeft (S.dualObj a)).obj p ≫ G') ⊗≫
    (M.tensorLeft (S.dualObj a)).obj p ◁ (triIso S ν').hom ⊗≫
    tensorLeftCell (S.dualObj a) (comate P.toPlanarPivotal y) ▷ swapFold S a X' ⊗≫
    (M.tensorLeft (S.dualObj a)).obj (P.dual n) ◁ (foldSlide S a r).hom ⊗≫
    (triIso S ν).inv ▷ r

section Inverse

variable (ν : SwapIso S n G) (ν' : SwapIso S m G') (r : X ⟶ X') (p : Y ⟶ Y')
  {x : (M.tensorLeft a).obj r ≫ m ⟶ n ≫ p} {y : n ≫ p ⟶ (M.tensorLeft a).obj r ≫ m}

/-- Bent mates of inverse mates compose to the identity. -/
theorem coBendSquare_comp_bendSquare
    (h : comate P.toPlanarPivotal y ≫ mate P.toPlanarPivotal x = 𝟙 _) :
    coBendSquare S ν ν' r p y ≫ bendSquare S ν ν' r p x = 𝟙 _ := by
  simp [bendSquare, coBendSquare, bicategoricalComp, BicategoricalCoherence.iso,
    Strict.associator_eqToIso, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    ← Functor.map_comp, h]

/-- Bent mates of inverse mates compose to the identity, in the other order. -/
theorem bendSquare_comp_coBendSquare
    (h : mate P.toPlanarPivotal x ≫ comate P.toPlanarPivotal y = 𝟙 _) :
    bendSquare S ν ν' r p x ≫ coBendSquare S ν ν' r p y = 𝟙 _ := by
  simp [bendSquare, coBendSquare, bicategoricalComp, BicategoricalCoherence.iso,
    Strict.associator_eqToIso, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    ← Functor.map_comp, h]

end Inverse

section Tetrahedron

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  (h : M.IsPrefusion k) {a b c e f g : B} {t₀₁₂ : M.tensorObj a b ⟶ e}
  {g₀₁₂ : M.tensorObj (S.dualObj a) e ⟶ b} (t₀₂₃ : M.tensorObj e c ⟶ g)
  (t₁₂₃ : M.tensorObj b c ⟶ f) {t₀₁₃ : M.tensorObj a f ⟶ g}
  {g₀₁₃ : M.tensorObj (S.dualObj a) g ⟶ f} (c₀₁₂ : SwapIso S t₀₁₂ g₀₁₂)
  (c₀₁₃ : SwapIso S t₀₁₃ g₀₁₃)

/-- The exchange of a tetrahedron is a bent mate. -/
theorem swapPos_eq_bendSquare (α : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    swapPos S t₀₂₃ t₁₂₃ h c₀₁₂ c₀₁₃ α = eqToHom (assocLeft_eq g₀₁₂ t₁₂₃) ≫
      bendSquare S (frontFaceIso S c₀₁₂ c) c₀₁₃ t₁₂₃ t₀₂₃
        (α ≫ eqToHom (assocLeft_eq t₀₁₂ t₀₂₃)) := by
  rw [swapPos_apply]
  dsimp only [swapLeftIso, swapRightIso, bendPostIso, SwapIso, swapTri, swapBend,
    Functor.comp_obj, postcomp]
  simp [bendSquare, triIso, bicategoricalComp,
    BicategoricalCoherence.iso, Strict.associator_eqToIso]
  congr!

/-- The exchange of a tetrahedron in the opposite direction is a bent mate. -/
theorem swapNeg_eq_coBendSquare (β : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃) :
    swapNeg S t₀₂₃ t₁₂₃ h c₀₁₂ c₀₁₃ β =
      coBendSquare S (frontFaceIso S c₀₁₂ c) c₀₁₃ t₁₂₃ t₀₂₃
          (eqToHom (assocLeft_eq t₀₁₂ t₀₂₃).symm ≫ β) ≫
        eqToHom (assocLeft_eq g₀₁₂ t₁₂₃).symm := by
  rw [swapNeg_apply]
  dsimp only [swapLeftIso, swapRightIso, bendPostIso, SwapIso, swapTri, swapBend,
    Functor.comp_obj, postcomp]
  simp [coBendSquare, triIso, bicategoricalComp,
    BicategoricalCoherence.iso, Strict.associator_eqToIso]
  erw [Iso.trans_hom, Category.assoc]
  rfl

end Tetrahedron

section Mate

variable {a' b' c' d' : B} {a b c d : B} {n : a ⟶ b} {p : b ⟶ d} {z : a ⟶ c} {t : c ⟶ d}
  {n' : a' ⟶ b'} {p' : b' ⟶ d'} {z' : a' ⟶ c'} {t' : c' ⟶ d'}

omit [Bicategory.Strict B] in
/-- Mates of equal squares. -/
theorem mate_heq (P : Bicategory.PlanarPivotal B) (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') (hn : HEq n n') (hz : HEq z z') (ht : HEq t t') (hp : HEq p p')
    {x : z ≫ t ⟶ n ≫ p} {x' : z' ≫ t' ⟶ n' ≫ p'} (hx : HEq x x') :
    HEq (mate P x) (mate P x') := by
  subst ha hb hc hd
  obtain rfl := eq_of_heq hn
  obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hp
  rw [eq_of_heq hx]

omit [Bicategory.Strict B] in
/-- Mates of equal squares in the opposite direction. -/
theorem comate_heq (P : Bicategory.PlanarPivotal B) (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') (hn : HEq n n') (hz : HEq z z') (ht : HEq t t') (hp : HEq p p')
    {y : n ≫ p ⟶ z ≫ t} {y' : n' ≫ p' ⟶ z' ≫ t'} (hy : HEq y y') :
    HEq (comate P y) (comate P y') := by
  subst ha hb hc hd
  obtain rfl := eq_of_heq hn
  obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hp
  rw [eq_of_heq hy]

end Mate

section Congr

variable {W W' Z Z' : B} {n' : M.tensorObj a W ⟶ Z} {m' : M.tensorObj a W' ⟶ Z'}
  {H : M.tensorObj (S.dualObj a) Z ⟶ W} {H' : M.tensorObj (S.dualObj a) Z' ⟶ W'}
  {ν : SwapIso S n G} {ν' : SwapIso S m G'} {μ : SwapIso S n' H} {μ' : SwapIso S m' H'}
  {r : X ⟶ X'} {p : Y ⟶ Y'} {r₁ : W ⟶ W'} {p₁ : Z ⟶ Z'}

/-- Bent mates of equal squares. -/
theorem bendSquare_congr (hX : X = W) (hX' : X' = W') (hY : Y = Z) (hY' : Y' = Z')
    (hn : HEq n n') (hm : HEq m m') (hG : HEq G H) (hG' : HEq G' H') (hν : HEq ν μ)
    (hν' : HEq ν' μ') (hr : HEq r r₁) (hp : HEq p p₁) {x : (M.tensorLeft a).obj r ≫ m ⟶ n ≫ p}
    {x₁ : (M.tensorLeft a).obj r₁ ≫ m' ⟶ n' ≫ p₁} (hx : HEq x x₁) :
    HEq (bendSquare S ν ν' r p x) (bendSquare S μ μ' r₁ p₁ x₁) := by
  subst hX hX' hY hY'
  obtain rfl := eq_of_heq hn
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hG
  obtain rfl := eq_of_heq hG'
  obtain rfl := eq_of_heq hν
  obtain rfl := eq_of_heq hν'
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hp
  rw [eq_of_heq hx]

/-- Bent mates of equal squares in the opposite direction. -/
theorem coBendSquare_congr (hX : X = W) (hX' : X' = W') (hY : Y = Z) (hY' : Y' = Z')
    (hn : HEq n n') (hm : HEq m m') (hG : HEq G H) (hG' : HEq G' H') (hν : HEq ν μ)
    (hν' : HEq ν' μ') (hr : HEq r r₁) (hp : HEq p p₁) {y : n ≫ p ⟶ (M.tensorLeft a).obj r ≫ m}
    {y₁ : n' ≫ p₁ ⟶ (M.tensorLeft a).obj r₁ ≫ m'} (hy : HEq y y₁) :
    HEq (coBendSquare S ν ν' r p y) (coBendSquare S μ μ' r₁ p₁ y₁) := by
  subst hX hX' hY hY'
  obtain rfl := eq_of_heq hn
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hG
  obtain rfl := eq_of_heq hG'
  obtain rfl := eq_of_heq hν
  obtain rfl := eq_of_heq hν'
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hp
  rw [eq_of_heq hy]

end Congr

section TensorRight

variable (D : B) (ν : SwapIso S n G) (ν' : SwapIso S m G') (r : X ⟶ X') (p : Y ⟶ Y')

omit r p in
/-- The adjoint of a first factor, tensored with `a#`. -/
theorem bendDual_frontFace_heq (t : M.tensorObj a X ⟶ Y) :
    HEq ((M.tensorLeft (S.dualObj a)).obj (P.dual (frontFace t D)))
      ((M.tensorRight D).obj ((M.tensorLeft (S.dualObj a)).obj (P.dual t))) :=
  (M.tensorLeft_obj_congr rfl rfl (M.tensorObj_assoc _ _ _).symm
    (dual_frontFace_heq t D)).trans (M.tensorLeft_tensorRight_obj _ _ _)

omit r p in
/-- The bend of the adjoint of a first factor. -/
theorem bendTri_frontFace_heq (t : M.tensorObj a X ⟶ Y) :
    HEq ((M.tensorLeft (S.dualObj a)).obj (P.dual (frontFace t D)) ≫
        swapFold S a (M.tensorObj X D))
      ((M.tensorRight D).obj ((M.tensorLeft (S.dualObj a)).obj (P.dual t) ≫ swapFold S a X)) :=
  (comp_heq_comp (M.tensorObj_assoc _ _ _).symm (by simp only [M.tensorObj_assoc]) rfl
    (bendDual_frontFace_heq S D t) (tensorRight_swapFold_heq S a X D).symm).trans
      (heq_of_eq (M.tensorRight_comp _ _ _).symm)

omit r p in
/-- The isomorphism of a first factor is that of the 1-morphism tensored. -/
theorem triIso_frontFace_heq {t : M.tensorObj a X ⟶ Y}
    {T : M.tensorObj (S.dualObj a) Y ⟶ X} (μ : SwapIso S t T) :
    HEq (triIso S (frontFaceIso S μ D)).hom ((M.tensorRight D).map (triIso S μ).hom) ∧
      HEq (triIso S (frontFaceIso S μ D)).inv ((M.tensorRight D).map (triIso S μ).inv) :=
  ⟨(comp_eqToHom_cell_heq _ (frontFace_swapTri S t D)).trans (eqToHom_whiskerLeft_heq _ _),
    (eqToHom_comp_cell_heq (frontFace_swapTri S t D).symm _).trans
      (eqToHom_whiskerLeft_heq _ _)⟩

omit p in
/-- A 1-morphism tensored on the two sides by the two objects of the fold. -/
theorem bendTensor_heq :
    HEq ((M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj ((M.tensorRight D).obj r)))
      ((M.tensorRight D).obj ((M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj r))) :=
  (M.tensorLeft_obj_congr rfl (M.tensorObj_assoc _ _ _).symm (M.tensorObj_assoc _ _ _).symm
    (M.tensorLeft_tensorRight_obj _ _ r)).trans (M.tensorLeft_tensorRight_obj _ _ _)

omit p in
/-- The two sides of the slide through the tensored fold. -/
theorem foldSlide_sides_heq :
    HEq ((M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj ((M.tensorRight D).obj r)) ≫
        swapFold S a (M.tensorObj X' D))
      ((M.tensorRight D).obj ((M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj r) ≫
        swapFold S a X')) ∧
      HEq (swapFold S a (M.tensorObj X D) ≫ (M.tensorRight D).obj r)
        ((M.tensorRight D).obj (swapFold S a X ≫ r)) :=
  ⟨(comp_heq_comp (by simp only [M.tensorObj_assoc]) (by simp only [M.tensorObj_assoc]) rfl
      (bendTensor_heq S D r) (tensorRight_swapFold_heq S a X' D).symm).trans
        (heq_of_eq (M.tensorRight_comp _ _ _).symm),
    (comp_heq_comp (by simp only [M.tensorObj_assoc]) rfl rfl
      (tensorRight_swapFold_heq S a X D).symm HEq.rfl).trans
        (heq_of_eq (M.tensorRight_comp _ _ _).symm)⟩

/-- The two sides of the tensored mate. -/
theorem mate_sides_heq :
    HEq ((M.tensorLeft (S.dualObj a)).obj
        (P.dual (frontFace n D) ≫ (M.tensorLeft a).obj ((M.tensorRight D).obj r)))
      ((M.tensorRight D).obj ((M.tensorLeft (S.dualObj a)).obj
        (P.dual n ≫ (M.tensorLeft a).obj r))) ∧
      HEq ((M.tensorLeft (S.dualObj a)).obj ((M.tensorRight D).obj p ≫ P.dual (frontFace m D)))
        ((M.tensorRight D).obj ((M.tensorLeft (S.dualObj a)).obj (p ≫ P.dual m))) :=
  ⟨(M.tensorLeft_obj_congr rfl rfl (M.tensorObj_assoc _ _ _).symm
      ((comp_heq_comp rfl (M.tensorObj_assoc _ _ _).symm (M.tensorObj_assoc _ _ _).symm
        (dual_frontFace_heq n D) (M.tensorLeft_tensorRight_obj _ _ r)).trans
          (heq_of_eq (M.tensorRight_comp _ _ _).symm))).trans (M.tensorLeft_tensorRight_obj _ _ _),
    (M.tensorLeft_obj_congr rfl rfl (M.tensorObj_assoc _ _ _).symm
      ((comp_heq_comp rfl rfl (M.tensorObj_assoc _ _ _).symm HEq.rfl
        (dual_frontFace_heq m D)).trans
          (heq_of_eq (M.tensorRight_comp _ _ _).symm))).trans (M.tensorLeft_tensorRight_obj _ _ _)⟩

/-- The bent mate of a tensored square. -/
theorem bendSquare_tensorRight (x : (M.tensorLeft a).obj r ≫ m ⟶ n ≫ p)
    (x' : (M.tensorLeft a).obj ((M.tensorRight D).obj r) ≫ frontFace m D ⟶
      frontFace n D ≫ (M.tensorRight D).obj p) (hx : HEq x' ((M.tensorRight D).map x)) :
    HEq (bendSquare S (frontFaceIso S ν D) (frontFaceIso S ν' D) ((M.tensorRight D).obj r)
      ((M.tensorRight D).obj p) x') ((M.tensorRight D).map (bendSquare S ν ν' r p x)) := by
  dsimp only [bendSquare, tensorLeftCell]
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
    eqToIso.hom, eqToIso.inv, comp_whiskerRight, eqToHom_whiskerRight, id_whiskerRight,
    Category.assoc, Category.id_comp, Category.comp_id,
    eqToHom_trans_assoc, Functor.map_comp, eqToHom_map, M.tensorRight_whiskerLeft,
    M.tensorRight_whiskerRight]
  have h₁ : ∀ Z : B, M.tensorObj (S.dualObj a) (M.tensorObj Z D) =
      M.tensorObj (M.tensorObj (S.dualObj a) Z) D := fun Z => (M.tensorObj_assoc _ _ _).symm
  have h₂ : ∀ Z : B, M.tensorObj (S.dualObj a) (M.tensorObj a (M.tensorObj Z D)) =
      M.tensorObj (M.tensorObj (S.dualObj a) (M.tensorObj a Z)) D := fun Z => by
    simp only [M.tensorObj_assoc]
  have hp := M.tensorLeft_tensorRight_obj (S.dualObj a) D p
  have e := M.tensorObj_assoc a X D
  have e' := M.tensorObj_assoc a X' D
  have hm : HEq (mate P.toPlanarPivotal x')
      ((M.tensorRight D).map (mate P.toPlanarPivotal x)) :=
    ((mate_heq P.toPlanarPivotal e.symm rfl e'.symm rfl (frontFace_heq n D)
      (M.tensorLeft_tensorRight_obj _ _ r) (frontFace_heq m D) HEq.rfl
      (x' := tensorRightCell D x) (hx.trans (eqToHom_conj_cell_heq _ _ _).symm)).trans
        (heq_of_eq (mate_tensorRight P D x))).trans
      ((eqToHom_conj_cell_heq _ _ _).trans (eqToHom_conj_cell_heq _ _ _))
  refine four_cells_heq (h₁ Y) rfl _ _ _ _ _ _ _ _
    (comp_heq_comp (h₁ Y) rfl rfl (frontFace_heq G D) HEq.rfl)
    (comp_heq_comp (h₁ Y) rfl rfl (bendTri_frontFace_heq S D n) HEq.rfl)
    (comp_heq_comp (h₁ Y) (h₂ X) rfl (bendDual_frontFace_heq S D n) (foldSlide_sides_heq S D r).1)
    (comp_heq_comp (h₁ Y) (h₂ X') rfl (mate_sides_heq S D (n := n) (m := m) r p).2
      (tensorRight_swapFold_heq S a X' D).symm)
    (comp_heq_comp (h₁ Y) (h₁ Y') rfl hp (frontFace_heq G' D)) ?_ ?_ ?_ ?_
  · exact whiskerRight_cell_heq (h₁ Y) rfl rfl (frontFace_heq G D) (bendTri_frontFace_heq S D n)
      (triIso_frontFace_heq S D ν).1 HEq.rfl
  · exact whiskerLeft_cell_heq (h₁ Y) (h₂ X) rfl (bendDual_frontFace_heq S D n)
      (foldSlide_sides_heq S D r).2 (foldSlide_sides_heq S D r).1
      (inv_heq_of_hom_heq (h₂ X) rfl (foldSlide_sides_heq S D r).1 (foldSlide_sides_heq S D r).2 _
        ((M.tensorRight D).mapIso (foldSlide S a r)) (foldSlide_tensorRight S a D r))
  · exact whiskerRight_cell_heq (h₁ Y) (h₂ X') rfl (mate_sides_heq S D (n := n) (m := m) r p).1
      (mate_sides_heq S D (n := n) (m := m) r p).2
      ((M.tensorLeft_map_congr rfl rfl (M.tensorObj_assoc _ _ _).symm
        (comp_heq_comp rfl e.symm e'.symm (dual_frontFace_heq n D)
          (M.tensorLeft_tensorRight_obj _ _ r) |>.trans
            (heq_of_eq (M.tensorRight_comp _ _ _).symm))
        ((comp_heq_comp rfl rfl e'.symm HEq.rfl
          (dual_frontFace_heq m D)).trans (heq_of_eq (M.tensorRight_comp _ _ _).symm))
        hm).trans (M.tensorLeft_tensorRight_map _ _ _))
      (tensorRight_swapFold_heq S a X' D).symm
  · exact whiskerLeft_cell_heq (h₁ Y) (h₁ Y') rfl hp (bendTri_frontFace_heq S D m)
      (frontFace_heq G' D) (triIso_frontFace_heq S D ν').2

/-- The bent mate of a tensored square in the opposite direction. -/
theorem coBendSquare_tensorRight (y : n ≫ p ⟶ (M.tensorLeft a).obj r ≫ m)
    (y' : frontFace n D ≫ (M.tensorRight D).obj p ⟶
      (M.tensorLeft a).obj ((M.tensorRight D).obj r) ≫ frontFace m D)
    (hy : HEq y' ((M.tensorRight D).map y)) :
    HEq (coBendSquare S (frontFaceIso S ν D) (frontFaceIso S ν' D) ((M.tensorRight D).obj r)
      ((M.tensorRight D).obj p) y') ((M.tensorRight D).map (coBendSquare S ν ν' r p y)) := by
  dsimp only [coBendSquare, tensorLeftCell]
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
    eqToIso.hom, eqToIso.inv, comp_whiskerRight, eqToHom_whiskerRight, id_whiskerRight,
    Category.assoc, Category.id_comp, Category.comp_id,
    eqToHom_trans_assoc, Functor.map_comp, eqToHom_map, M.tensorRight_whiskerLeft,
    M.tensorRight_whiskerRight]
  have h₁ : ∀ Z : B, M.tensorObj (S.dualObj a) (M.tensorObj Z D) =
      M.tensorObj (M.tensorObj (S.dualObj a) Z) D := fun Z => (M.tensorObj_assoc _ _ _).symm
  have h₂ : ∀ Z : B, M.tensorObj (S.dualObj a) (M.tensorObj a (M.tensorObj Z D)) =
      M.tensorObj (M.tensorObj (S.dualObj a) (M.tensorObj a Z)) D := fun Z => by
    simp only [M.tensorObj_assoc]
  have hp := M.tensorLeft_tensorRight_obj (S.dualObj a) D p
  have e := M.tensorObj_assoc a X D
  have e' := M.tensorObj_assoc a X' D
  have hm : HEq (comate P.toPlanarPivotal y')
      ((M.tensorRight D).map (comate P.toPlanarPivotal y)) :=
    ((comate_heq P.toPlanarPivotal e.symm rfl e'.symm rfl (frontFace_heq n D)
      (M.tensorLeft_tensorRight_obj _ _ r) (frontFace_heq m D) HEq.rfl
      (y' := tensorRightCell D y) (hy.trans (eqToHom_conj_cell_heq _ _ _).symm)).trans
        (heq_of_eq (comate_tensorRight P D y))).trans
      ((eqToHom_conj_cell_heq _ _ _).trans (eqToHom_conj_cell_heq _ _ _))
  refine four_cells_heq (h₁ Y) rfl _ _ _ _ _ _ _ _
    (comp_heq_comp (h₁ Y) (h₁ Y') rfl hp (frontFace_heq G' D))
    (comp_heq_comp (h₁ Y) (h₁ Y') rfl hp (bendTri_frontFace_heq S D m))
    (comp_heq_comp (h₁ Y) (h₂ X') rfl (mate_sides_heq S D (n := n) (m := m) r p).1
      (tensorRight_swapFold_heq S a X' D).symm)
    (comp_heq_comp (h₁ Y) (h₂ X) rfl (bendDual_frontFace_heq S D n) (foldSlide_sides_heq S D r).2)
    (comp_heq_comp (h₁ Y) rfl rfl (frontFace_heq G D) HEq.rfl) ?_ ?_ ?_ ?_
  · exact whiskerLeft_cell_heq (h₁ Y) (h₁ Y') rfl hp (frontFace_heq G' D)
      (bendTri_frontFace_heq S D m) (triIso_frontFace_heq S D ν').1
  · exact whiskerRight_cell_heq (h₁ Y) (h₂ X') rfl (mate_sides_heq S D (n := n) (m := m) r p).2
      (mate_sides_heq S D (n := n) (m := m) r p).1
      ((M.tensorLeft_map_congr rfl rfl (M.tensorObj_assoc _ _ _).symm
        ((comp_heq_comp rfl rfl e'.symm HEq.rfl
          (dual_frontFace_heq m D)).trans (heq_of_eq (M.tensorRight_comp _ _ _).symm))
        (comp_heq_comp rfl e.symm e'.symm (dual_frontFace_heq n D)
          (M.tensorLeft_tensorRight_obj _ _ r) |>.trans
            (heq_of_eq (M.tensorRight_comp _ _ _).symm))
        hm).trans (M.tensorLeft_tensorRight_map _ _ _))
      (tensorRight_swapFold_heq S a X' D).symm
  · exact whiskerLeft_cell_heq (h₁ Y) (h₂ X) rfl (bendDual_frontFace_heq S D n)
      (foldSlide_sides_heq S D r).1 (foldSlide_sides_heq S D r).2 (foldSlide_tensorRight S a D r)
  · exact whiskerRight_cell_heq (h₁ Y) rfl rfl (bendTri_frontFace_heq S D n) (frontFace_heq G D)
      (triIso_frontFace_heq S D ν).2 HEq.rfl

end TensorRight

section Interchange

variable {b e C C' : B} {t : M.tensorObj a b ⟶ e} {g : M.tensorObj (S.dualObj a) e ⟶ b}
  (ν : SwapIso S t g) (k : C ⟶ C')

/-- **The bent mate of an inverse interchanger** is the interchanger. -/
theorem coBendSquare_interchange
    (y : frontFace t C ≫ (M.tensorLeft e).obj k ⟶
      (M.tensorLeft a).obj ((M.tensorLeft b).obj k) ≫ frontFace t C')
    (hy : HEq y (M.interchange t k).inv) :
    HEq (coBendSquare S (frontFaceIso S ν C) (frontFaceIso S ν C') ((M.tensorLeft b).obj k)
      ((M.tensorLeft e).obj k) y) (M.interchange g k).hom := by
  have hnat := M.interchange_naturality_left (triIso S ν).hom k
  rw [M.interchange_comp_left] at hnat
  dsimp only [coBendSquare, tensorLeftCell]
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
    eqToIso.hom, eqToIso.inv, comp_whiskerRight, eqToHom_whiskerRight, id_whiskerRight,
    Category.assoc, Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_trans_assoc]
    at hnat ⊢
  have hg : (M.interchange g k).hom = _ :=
    ((whiskerRightIso ((M.tensorRight C).mapIso (triIso S ν)) _).eq_comp_inv).mpr hnat.symm
  simp only [whiskerRightIso_inv, Functor.mapIso_inv, Category.assoc] at hg
  rw [hg]
  have h₁ : ∀ Z : B, M.tensorObj (S.dualObj a) (M.tensorObj e Z) =
      M.tensorObj (M.tensorObj (S.dualObj a) e) Z := fun Z => (M.tensorObj_assoc _ _ _).symm
  have h₂ : ∀ Z : B, M.tensorObj (S.dualObj a) (M.tensorObj a (M.tensorObj b Z)) =
      M.tensorObj (M.tensorObj (S.dualObj a) (M.tensorObj a b)) Z := fun Z => by
    simp only [M.tensorObj_assoc]
  have hk := M.tensorLeft_tensorLeft_obj (S.dualObj a) e k
  have hkb : HEq ((M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj ((M.tensorLeft b).obj k)))
      ((M.tensorLeft (M.tensorObj (S.dualObj a) (M.tensorObj a b))).obj k) :=
    (M.tensorLeft_obj_congr rfl (M.tensorObj_assoc a b C).symm (M.tensorObj_assoc a b C').symm
      (M.tensorLeft_tensorLeft_obj a b k)).trans (M.tensorLeft_tensorLeft_obj _ _ k)
  have hf : ∀ Z : B, HEq (swapFold S a (M.tensorObj b Z))
      ((M.tensorRight Z).obj (swapFold S a b)) := fun Z => (tensorRight_swapFold_heq S a b Z).symm
  have hE := M.tensorObj_assoc (S.dualObj a) a b
  have hb := M.tensorObj_unit_left b
  have hy' : HEq (comate P.toPlanarPivotal y) (M.interchange (P.dual t) k).hom :=
    ((comate_heq P.toPlanarPivotal (M.tensorObj_assoc a b C).symm rfl
      (M.tensorObj_assoc a b C').symm rfl (frontFace_heq t C)
      (M.tensorLeft_tensorLeft_obj a b k) (frontFace_heq t C') HEq.rfl hy).trans
        (heq_of_eq (comate_interchange P t k))).trans (eqToHom_conj_cell_heq _ _ _)
  refine four_cells_heq₀ (h₁ C) rfl _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact comp_heq_comp (h₁ C) (h₁ C') rfl hk (frontFace_heq g C')
  · exact comp_heq_comp (h₁ C) (h₁ C') rfl hk (bendTri_frontFace_heq S C' t)
  · refine comp_heq_comp (h₁ C) (h₂ C') rfl ?_ (hf C')
    exact (heq_of_eq (M.tensorLeft_comp _ _ _)).trans (comp_heq_comp (h₁ C) (h₂ C) (h₂ C')
      (bendDual_frontFace_heq S C t) hkb)
  · exact comp_heq_comp (h₁ C) (h₂ C) rfl (bendDual_frontFace_heq S C t)
      (comp_heq_comp (h₂ C) rfl rfl (hf C) HEq.rfl)
  · exact comp_heq_comp (h₁ C) rfl rfl (frontFace_heq g C) HEq.rfl
  · exact whiskerLeft_cell_heq (h₁ C) (h₁ C') rfl hk (frontFace_heq g C')
      (bendTri_frontFace_heq S C' t) (triIso_frontFace_heq S C' ν).1
  · refine whiskerRight_cell_heq (h₁ C) (h₂ C') rfl ?_ ?_ ?_ (hf C')
    · exact (heq_of_eq (M.tensorLeft_comp _ _ _)).trans (comp_heq_comp (h₁ C) (h₁ C') (h₂ C')
        hk (bendDual_frontFace_heq S C' t))
    · exact (heq_of_eq (M.tensorLeft_comp _ _ _)).trans (comp_heq_comp (h₁ C) (h₂ C) (h₂ C')
        (bendDual_frontFace_heq S C t) hkb)
    · exact (M.tensorLeft_map_congr rfl rfl (M.tensorObj_assoc a b C').symm
        (comp_heq_comp rfl rfl (M.tensorObj_assoc a b C').symm HEq.rfl (dual_frontFace_heq t C'))
        (comp_heq_comp rfl (M.tensorObj_assoc a b C).symm (M.tensorObj_assoc a b C').symm
          (dual_frontFace_heq t C) (M.tensorLeft_tensorLeft_obj a b k))
        hy').trans (M.interchange_tensorLeft _ _ _).symm
  · refine whiskerLeft_cell_heq (h₁ C) (h₂ C) rfl (bendDual_frontFace_heq S C t) ?_ ?_ ?_
    · exact comp_heq_comp (h₂ C) (h₂ C') rfl hkb (hf C')
    · exact comp_heq_comp (h₂ C) rfl rfl (hf C) HEq.rfl
    · exact (foldSlide_hom_heq S a _).trans
        ((M.interchange_tensorRight_tensorLeft b (S.evDual a) k).symm.trans
          (Word.interchange_heq_congr hE hb rfl rfl (swapFold_heq S a b).symm HEq.rfl))
  · exact whiskerRight_cell_heq (h₁ C) rfl rfl (bendTri_frontFace_heq S C t) (frontFace_heq g C)
      (triIso_frontFace_heq S C ν).2 HEq.rfl

/-- **The bent mate of an interchanger** is the inverse interchanger. -/
theorem bendSquare_interchange
    (x : (M.tensorLeft a).obj ((M.tensorLeft b).obj k) ≫ frontFace t C' ⟶
      frontFace t C ≫ (M.tensorLeft e).obj k)
    (hx : HEq x (M.interchange t k).hom) :
    HEq (bendSquare S (frontFaceIso S ν C) (frontFaceIso S ν C') ((M.tensorLeft b).obj k)
      ((M.tensorLeft e).obj k) x) (M.interchange g k).inv := by
  have hC := (M.tensorObj_assoc a b C).symm
  have hC' := (M.tensorObj_assoc a b C').symm
  let χ := isoCast hC.symm rfl
    (comp_heq_comp hC hC' rfl (M.tensorLeft_tensorLeft_obj a b k) (frontFace_heq t C')).symm
    (comp_heq_comp hC rfl rfl (frontFace_heq t C) HEq.rfl).symm (M.interchange t k)
  have hχ : χ.hom = x := eq_of_heq ((isoCast_hom_heq _ _ _ _ _).trans hx.symm)
  have hχ' : HEq χ.inv (M.interchange t k).inv :=
    inv_heq_of_hom_heq hC rfl (comp_heq_comp hC hC' rfl (M.tensorLeft_tensorLeft_obj a b k)
      (frontFace_heq t C')) (comp_heq_comp hC rfl rfl (frontFace_heq t C) HEq.rfl) χ
      (M.interchange t k) (isoCast_hom_heq _ _ _ _ _)
  have hm : HEq (mate P.toPlanarPivotal χ.hom) (M.interchange (P.dual t) k).inv :=
    ((mate_heq P.toPlanarPivotal hC rfl hC' rfl (frontFace_heq t C)
      (M.tensorLeft_tensorLeft_obj a b k) (frontFace_heq t C') HEq.rfl
      (isoCast_hom_heq _ _ _ _ _)).trans
        (heq_of_eq (mate_interchange P t k))).trans (eqToHom_conj_cell_heq _ _ _)
  have hc : HEq (comate P.toPlanarPivotal χ.inv) (M.interchange (P.dual t) k).hom :=
    ((comate_heq P.toPlanarPivotal hC rfl hC' rfl (frontFace_heq t C)
      (M.tensorLeft_tensorLeft_obj a b k) (frontFace_heq t C') HEq.rfl hχ').trans
        (heq_of_eq (comate_interchange P t k))).trans (eqToHom_conj_cell_heq _ _ _)
  have hs : HEq (P.dual (frontFace t C) ≫ (M.tensorLeft a).obj ((M.tensorLeft b).obj k))
      ((M.tensorRight C).obj (P.dual t) ≫ (M.tensorLeft (M.tensorObj a b)).obj k) :=
    comp_heq_comp rfl hC hC' (dual_frontFace_heq t C) (M.tensorLeft_tensorLeft_obj a b k)
  have ht : HEq ((M.tensorLeft e).obj k ≫ P.dual (frontFace t C'))
      ((M.tensorLeft e).obj k ≫ (M.tensorRight C').obj (P.dual t)) :=
    comp_heq_comp rfl rfl hC' HEq.rfl (dual_frontFace_heq t C')
  have h₁ : mate P.toPlanarPivotal χ.hom ≫ comate P.toPlanarPivotal χ.inv = 𝟙 _ := by
    refine eq_of_heq ((comp_cell_heq rfl hC' hs ht hs hm hc).trans ?_)
    rw [Iso.inv_hom_id]
    exact id_cell_heq rfl hC'.symm hs.symm
  have h₂ : comate P.toPlanarPivotal χ.inv ≫ mate P.toPlanarPivotal χ.hom = 𝟙 _ := by
    refine eq_of_heq ((comp_cell_heq rfl hC' ht hs ht hc hm).trans ?_)
    rw [Iso.hom_inv_id]
    exact id_cell_heq rfl hC'.symm ht.symm
  subst hχ
  refine inv_heq_of_hom_heq (M.tensorObj_assoc (S.dualObj a) e C).symm rfl ?_ ?_
    ⟨_, _, coBendSquare_comp_bendSquare S _ _ _ _ h₂, bendSquare_comp_coBendSquare S _ _ _ _ h₁⟩
    (M.interchange g k) (coBendSquare_interchange S ν k χ.inv hχ')
  · exact comp_heq_comp (M.tensorObj_assoc _ _ _).symm (M.tensorObj_assoc _ _ _).symm rfl
      (M.tensorLeft_tensorLeft_obj (S.dualObj a) e k) (frontFace_heq g C')
  · exact comp_heq_comp (M.tensorObj_assoc _ _ _).symm rfl rfl (frontFace_heq g C) HEq.rfl

end Interchange

end DouglasReutter.Reorder
