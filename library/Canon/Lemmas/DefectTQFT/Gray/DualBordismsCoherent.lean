import Canon.Lemmas.DefectTQFT.Gray.DualBordisms
import Canon.Lemmas.DefectTQFT.Gray.BordismsCoherent
import Canon.Lemmas.DefectTQFT.Gray.Builder.DualRealisation

/-!
# Coherent dual bordisms give a linear Gray category with duals

A braided monoidal functor to modules turns the equations between the U-bends, folds and
triangulator balls into the laws of the dual operations, so the operations form a linear Gray
category with duals.

## Main results

* `DefectTQFT.DualGrayBordisms.HasTriangulatorEquations.isLinearGrayCategoryWithDuals`.
-/

universe wk w uc v u u₀

open CategoryTheory MonoidalCategory Bicategory

namespace DefectTQFT

open TensorValue GrayOperations.IsCoherent
open scoped GrayOperations.IsCoherent

namespace GrayData

/-- The straight 2-morphism of a product is that of the factors. -/
theorem straight_obj (G : GrayData.{w, v, u, u₀}) {a b c : G.Obj} (f : G.Hom a b)
    (g : G.Hom b c) :
    eqToHom (G.obj_assoc f g (G.id c)) ≫ G.lmap f (straight g) ≫
      eqToHom (G.obj_assoc f (G.id b) g).symm ≫ G.rmap (straight f) g ≫
        eqToHom (G.obj_assoc (G.id a) f g) = straight (G.obj f g) := by
  simp [straight, lmap_eqToHom, rmap_eqToHom]

/-- The straight 2-morphism of an identity is the identity. -/
theorem straight_id (G : GrayData.{w, v, u, u₀}) (a : G.Obj) :
    straight (G.id a) = 𝟙 (G.obj (G.id a) (G.id a)) :=
  eqToHom_refl _ _

/-- The Z of an identity is the identity. -/
theorem zorro_id' (G : GrayData.{w, v, u, u₀}) (D : G.FoldData) (a : G.Obj) :
    D.zorro (G.id a) = 𝟙 (G.obj (G.id a) (G.id a)) :=
  (D.zorro_id a).trans (G.straight_id a)

end GrayData

namespace DualGrayBordisms

/-- An isomorphism moved along equalities of its ends keeps its morphism. -/
theorem exists_iso_heq {B : Type*} [Category B] {x y x' y' : B} (hx : x = x') (hy : y = y')
    (i : x ≅ y) : ∃ j : x' ≅ y', HEq j.hom i.hom := by
  subst hx hy
  exact ⟨i, HEq.rfl⟩

/-- A one-sided inverse of an isomorphism is its inverse. -/
theorem eq_inv_of_comp_hom {B : Type*} [Category B] {x y : B} (i : x ≅ y) (u : y ⟶ x)
    (h : u ≫ i.hom = 𝟙 y) : u = i.inv :=
  i.comp_hom_eq_id.1 h

/-- Two bracketings of an exchange of folds. -/
theorem assoc_exchange {B : Type*} [Bicategory B] [Bicategory.Strict B] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : B}
    (p₁ : x₀ ⟶ x₁) (p₂ : x₁ ⟶ x₂) (p₃ : x₂ ⟶ x₃) (p₄ : x₃ ⟶ x₄) (p₅ : x₄ ⟶ x₅) (p₆ : x₅ ⟶ x₆) :
    p₁ ≫ (p₂ ≫ p₃) ≫ p₄ ≫ p₅ ≫ p₆ = p₁ ≫ p₂ ≫ p₃ ≫ p₄ ≫ p₅ ≫ p₆ := by
  simp

/-- A closed chain of three cells in two bracketings. -/
theorem loop_eq {B : Type*} [Category B] {x a₀ a₁ b₀ b₁ c₀ c₁ c₂ c₃ : B} {A : a₀ ⟶ a₁}
    {M : b₀ ⟶ b₁} {E : c₀ ⟶ c₁} (p₀ : x = a₀) (p₁ : a₁ = b₀) (p₂ : b₁ = c₀) (q : c₁ = x)
    {r₁ : c₁ = c₂} {r₂ : c₂ = c₃} {p₃ : c₃ = x}
    (h : eqToHom p₀ ≫ (A ≫ eqToHom p₁ ≫ (M ≫ eqToHom p₂ ≫ E ≫ eqToHom r₁) ≫ eqToHom r₂) ≫
        eqToHom p₃ = 𝟙 x) :
    eqToHom p₀ ≫ A ≫ eqToHom p₁ ≫ M ≫ eqToHom p₂ ≫ E ≫ eqToHom q = 𝟙 x := by
  subst p₀ p₁ p₂ r₁ r₂ p₃
  simpa using h

/-- Seven 1-morphisms in two bracketings. -/
theorem assoc₇ {B : Type*} [Bicategory B] [Bicategory.Strict B] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : B}
    (p₁ : x₀ ⟶ x₁) (p₂ : x₁ ⟶ x₂) (p₃ : x₂ ⟶ x₃) (p₄ : x₃ ⟶ x₄) (p₅ : x₄ ⟶ x₅) (p₆ : x₅ ⟶ x₆)
    (p₇ : x₆ ⟶ x₇) :
    (p₁ ≫ p₂ ≫ p₃) ≫ (p₄ ≫ p₅) ≫ p₆ ≫ p₇ = p₁ ≫ p₂ ≫ p₃ ≫ p₄ ≫ p₅ ≫ p₆ ≫ p₇ := by
  simp

/-- Three cells joined by identifications in two bracketings agree. -/
theorem chain_heq {B : Type*} [Category B] {x y x' y' : B}
    {a₀ a₁ b₀ b₁ b₂ c₁ c₂ c₃ a₀' a₁' b₀' b₁' c₁' : B}
    {A : a₀ ⟶ a₁} {M : b₀ ⟶ b₁} {E : b₂ ⟶ c₁} {A' : a₀' ⟶ a₁'} {M' : b₀' ⟶ b₁'} {E' : b₁' ⟶ c₁'}
    (p₀ : x = a₀) (p₁ : a₁ = b₀) (p₂ : b₁ = b₂) (r₁ : c₁ = c₂) (r₂ : c₂ = c₃) (p₃ : c₃ = y)
    (q₀ : x' = a₀')
    (q₁ : a₁' = b₀') (q₂ : c₁' = y') (hx : x = x') (hy : y = y') (ha₁ : a₁ = a₁') (hb₁ : b₁ = b₁')
    (hA : HEq A A')
    (hM : HEq M M') (hE : HEq E E') :
    HEq (eqToHom p₀ ≫ (A ≫ eqToHom p₁ ≫ (M ≫ eqToHom p₂ ≫ E ≫ eqToHom r₁) ≫ eqToHom r₂) ≫
        eqToHom p₃) (eqToHom q₀ ≫ A' ≫ eqToHom q₁ ≫ M' ≫ E' ≫ eqToHom q₂) := by
  subst hx hy p₀ p₁ p₂ r₁ r₂ p₃ q₀ ha₁ q₁ hb₁ q₂
  cases hA; cases hM; cases hE
  simp

/-- A composite conjugate to an identity is an identification. -/
theorem eq_eqToHom_of_conj {D : Type*} [Category D] {x y z v s : D} {A : x ⟶ y} {M : y ⟶ z}
    {E : z ⟶ v} (p : s = x) (q : v = s)
    (h : eqToHom p ≫ (A ≫ M ≫ E ≫ eqToHom rfl) ≫ eqToHom q = 𝟙 s) :
    A ≫ M ≫ E = eqToHom (p.symm.trans q.symm) := by
  subst p q
  simpa using h

variable {C : Type uc} [Category.{w} C] [MonoidalCategory C] [BraidedCategory C]
  {B : DualGrayBordisms.{w, uc, v, u, u₀} C} {k : Type wk} [Field k]
  (Z : C ⥤ ModuleCat.{wk} k) [Z.Braided]
  [hO : Fact (B.dualOperations Z).toGrayOperations.IsCoherent]

variable {a b : (B.dualOperations Z).Obj} {f g i : (B.dualOperations Z).Hom₁ a b}

/-- The 3-morphism that a ball gives. -/
noncomputable abbrev ballCell {X Y : f ⟶ g} (u : 𝟙_ C ⟶ B.sphere X Y) : X ⟶ Y := vec Z u

omit hO in
/-- The identity cell is the identification. -/
theorem idCell_eq (e : f = g) : (eqToHom e : f ⟶ g) = B.idCell e := by
  subst e; rfl

/-- The vector of two stacked balls is the composite of their vectors. -/
theorem ballCell_vcompBalls {X Y W : f ⟶ g} (u : 𝟙_ C ⟶ B.sphere X Y) (v : 𝟙_ C ⟶ B.sphere Y W) :
    ballCell Z (X := X) (Y := W) (B.vcompBalls u v) = ballCell Z u ≫ ballCell Z v :=
  (bilin_vec_vec Z u v B.vcomp).symm

/-- The vector of a ball beside a product strip on the left is a left whiskering. -/
theorem ballCell_hcompBalls_left (P : f ⟶ g) {X Y : g ⟶ i} (u : 𝟙_ C ⟶ B.sphere X Y) :
    ballCell Z (X := P ≫ X) (Y := P ≫ Y) (B.hcompBalls (B.idBall P) u) = P ◁ ballCell Z u :=
  (bilin_vec_vec Z (B.idBall P) u B.hcomp).symm

/-- The vector of a ball beside a product strip on the right is a right whiskering. -/
theorem ballCell_hcompBalls_right {X Y : f ⟶ g} (u : 𝟙_ C ⟶ B.sphere X Y) (Q : g ⟶ i) :
    ballCell Z (X := X ≫ Q) (Y := Y ≫ Q) (B.hcompBalls u (B.idBall Q)) = ballCell Z u ▷ Q :=
  (bilin_vec_vec Z u (B.idBall Q) B.hcomp).symm

/-- The vector of a rewritten ball is conjugate to the vector. -/
theorem ballCell_castBall {X Y X' Y' : f ⟶ g} (hX : X = X') (hY : Y = Y')
    (u : 𝟙_ C ⟶ B.sphere X Y) :
    ballCell Z (X := X') (Y := Y') (B.castBall hX hY u) =
      eqToHom hX.symm ≫ ballCell Z u ≫ eqToHom hY := by
  subst hX hY
  simp [GrayBordisms.castBall]

/-- The vector of a ball through a product strip of a 1-morphism in front. -/
theorem ballCell_leftStrip {c : (B.dualOperations Z).Obj} (h : (B.dualOperations Z).Hom₁ c a)
    {X Y : f ⟶ g}
    (u : 𝟙_ C ⟶ B.sphere X Y) :
    ballCell Z (u ≫ B.leftStrip h) =
      (grayData (B.dualOperations Z).toGrayOperations).lmap₂ h (ballCell Z u) :=
  (vec_comp Z u _).trans (bilin_left_vec Z _ _ _).symm

/-- The vector of a ball through a product strip of a 1-morphism behind. -/
theorem ballCell_rightStrip {c : (B.dualOperations Z).Obj} (h : (B.dualOperations Z).Hom₁ b c)
    {X Y : f ⟶ g}
    (u : 𝟙_ C ⟶ B.sphere X Y) :
    ballCell Z (u ≫ B.rightStrip h) =
      (grayData (B.dualOperations Z).toGrayOperations).rmap₂ (ballCell Z u) h :=
  (vec_comp Z u _).trans (bilin_right_vec Z _ _ _).symm

omit [Z.Braided] hO in
/-- A composite of morphisms acts on vectors in turn. -/
theorem map_comp_apply {M N P : C} (p : M ⟶ N) (q : N ⟶ P) (x : Z.obj M) :
    Z.map (p ≫ q) x = Z.map q (Z.map p x) := by
  simp

/-- A product strip on the left is a left whiskering. -/
theorem map_hcompStripLeft (P : f ⟶ g) {X Y : g ⟶ i} (φ : X ⟶ Y) :
    Z.map (B.hcompStripLeft P) φ = P ◁ φ :=
  (bilin_left_vec Z _ _ φ).symm

/-- A product strip on the right is a right whiskering. -/
theorem map_hcompStripRight {X Y : f ⟶ g} (φ : X ⟶ Y) (Q : g ⟶ i) :
    Z.map (B.hcompStripRight Q) φ = φ ▷ Q :=
  (bilin_right_vec Z _ _ φ).symm

/-- A ball placed below precomposes with its vector. -/
theorem map_before {X Y W : f ⟶ g} (u : 𝟙_ C ⟶ B.sphere X Y) (φ : Y ⟶ W) :
    Z.map (B.before u) φ = ballCell Z u ≫ φ :=
  (bilin_left_vec Z _ _ φ).symm

/-- Rewriting a sphere is conjugation by identifications. -/
theorem map_eqToHom_sphere {X Y X' Y' : f ⟶ g} (hX : X = X') (hY : Y = Y') (φ : X ⟶ Y) :
    Z.map (eqToHom (congrArg₂ B.sphere hX hY)) φ = eqToHom hX.symm ≫ φ ≫ eqToHom hY := by
  subst hX hY
  simp
  rfl

/-- A sphere beside a product strip on the left, above a ball. -/
theorem beside_left {U : f ⟶ i} {P : f ⟶ g} {X Y : g ⟶ i} (u : 𝟙_ C ⟶ B.sphere U (P ≫ X))
    (φ : X ⟶ Y) :
    Z.map (B.hcompStripLeft P ≫ B.before u) φ = ballCell Z (X := U) (Y := P ≫ X) u ≫ P ◁ φ :=
  (map_comp_apply Z _ _ φ).trans ((congrArg (Z.map _) (map_hcompStripLeft Z P φ)).trans
    (map_before Z u _))

/-- A sphere beside a product strip on the right, above a ball. -/
theorem beside_right {U : f ⟶ i} {X Y : f ⟶ g} {Q : g ⟶ i} (u : 𝟙_ C ⟶ B.sphere U (X ≫ Q))
    (φ : X ⟶ Y) :
    Z.map (B.hcompStripRight Q ≫ B.before u) φ = ballCell Z (X := U) (Y := X ≫ Q) u ≫ φ ▷ Q :=
  (map_comp_apply Z _ _ φ).trans ((congrArg (Z.map _) (map_hcompStripRight Z φ Q)).trans
    (map_before Z u _))

/-- An equation between strips beside U-bends is a slide of a 3-morphism through coevaluations. -/
theorem coev_slide {X Y : f ⟶ g} {ρ : B.sphere X Y ⟶ B.sphere (B.dagger Y) (B.dagger X)}
    (h : B.hcompStripLeft (B.dagger X) ≫ B.before (B.coevBall X) =
      ρ ≫ B.hcompStripRight Y ≫ B.before (B.coevBall Y)) (φ : X ⟶ Y) :
    (B.dualOperations Z).coevHom X ≫ (B.dualOperations Z).daggerHom X ◁ φ =
      (B.dualOperations Z).coevHom Y ≫
        (show (B.dualOperations Z).daggerHom Y ⟶ (B.dualOperations Z).daggerHom X from
          Z.map ρ φ) ▷ Y := by
  refine (beside_left Z (B.coevBall X) φ).symm.trans
    ((congrArg (fun m => Z.map m φ) h).trans ?_)
  exact (map_comp_apply Z ρ _ φ).trans (beside_right Z (B.coevBall Y) (Z.map ρ φ))

/-- The dual laws of the operations. -/
theorem IsDualCoherent.hasDualLaws (h : B.IsDualCoherent) : (B.dualOperations Z).HasDualLaws where
  dagger_id := h.dagger_id
  dagger_comp := h.dagger_comp
  dagger_dagger := h.dagger_dagger
  dagger_rmapHom := h.dagger_box₂_id
  dagger_lmapHom := h.dagger_id_box₂
  zigzag_dagger := fun {a b f g} X => by
    have e₀ : 𝟙 g ≫ (B.dualOperations Z).daggerHom X = (B.dualOperations Z).daggerHom X := by simp
    have e₁ : (B.dualOperations Z).daggerHom X ≫ 𝟙 f = (B.dualOperations Z).daggerHom X := by simp
    have hz := congrArg (ballCell Z (X := (B.dualOperations Z).daggerHom X)
      (Y := (B.dualOperations Z).daggerHom X))
      (h.zigzag_dagger X (Strict.assoc ((B.dualOperations Z).daggerHom X) X
        ((B.dualOperations Z).daggerHom X)).symm e₀ e₁)
    erw [ballCell_castBall, ballCell_vcompBalls, ballCell_hcompBalls_right, ballCell_castBall,
      ballCell_hcompBalls_left] at hz
    exact eq_eqToHom_of_conj _ _ hz
  
  zigzag := fun {a b f g} X => by
    have e₀ : X ≫ 𝟙 g = X := by simp
    have e₁ : 𝟙 f ≫ X = X := by simp
    have hz := congrArg (ballCell Z (X := X) (Y := X))
      (h.zigzag X (Strict.assoc X ((B.dualOperations Z).daggerHom X) X) e₀ e₁)
    erw [ballCell_castBall, ballCell_vcompBalls, ballCell_hcompBalls_left, ballCell_castBall,
      ballCell_hcompBalls_right] at hz
    exact eq_eqToHom_of_conj _ _ hz
  coev_id := fun {a b} f => by
    refine vec_heq_of_comp Z _ _ _ (h.coev_id f ?_)
    exact congrArg (B.sphere _) ((congrArg (B.comp₂ · (B.id₂ f)) (h.dagger_id f)).trans
      (hO.out.id_comp₂ (B.id₂ f)))
  coev_comp := fun {a b f g i} X Y => by
    have e : (B.dualOperations Z).daggerHom Y ≫ 𝟙 g ≫ Y = (B.dualOperations Z).daggerHom Y ≫ Y :=
      by simp
    have e' : (B.dualOperations Z).daggerHom (X ≫ Y) ≫ X ≫ Y =
        (B.dualOperations Z).daggerHom Y ≫ ((B.dualOperations Z).daggerHom X ≫ X) ≫ Y := by
      rw [show (B.dualOperations Z).daggerHom (X ≫ Y) = (B.dualOperations Z).daggerHom Y ≫
        (B.dualOperations Z).daggerHom X from h.dagger_comp X Y]
      simp
    refine (vec_heq_of_comp Z _ _ _ (h.coev_comp X Y e (congrArg (B.sphere _) e'))).trans
      (heq_of_eq ((ballCell_vcompBalls Z (B.coevBall Y) (B.castBall e rfl
        (B.insideBalls (B.dagger Y) (B.coevBall X) Y))).trans ?_))
    erw [ballCell_castBall, ballCell_hcompBalls_left, ballCell_hcompBalls_right]
    exact congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _) (Category.comp_id _))
  slide := fun {a b f g X Y} φ => by
    obtain ⟨ρ, h₁, h₂⟩ := h.slide X Y
    refine ⟨Z.map ρ φ, ?_, ?_⟩
    · exact coev_slide Z h₁ φ
    · have hz := congrArg (fun m => Z.map m φ) h₂
      refine (beside_left Z (B.coevBall (B.dagger Y)) (Z.map ρ φ)).symm.trans
        ((map_comp_apply Z ρ _ φ).symm.trans (hz.trans ?_))
      refine (map_comp_apply Z _ _ φ).trans ((congrArg (Z.map _)
        (map_eqToHom_sphere Z (h.dagger_dagger X).symm (h.dagger_dagger Y).symm φ)).trans ?_)
      exact beside_right Z (B.coevBall (B.dagger X)) _
  sharp_sharp := h.sharp_sharp
  sharp_id := h.sharp_id
  fold_id := h.fold_id
  sharp_comp := h.sharp_comp
  fold_comp := fun f g =>
    (h.fold_comp f g _).trans (heq_of_eq (congrArg (B.comp₂ _)
      (congrArg (B.comp₂ · _) (idCell_eq Z _).symm)))

/-- A ball rewritten to a cell equal to its vector has that cell as its vector. -/
theorem castBall_heq_hom {X Y X' Y' : f ⟶ g} {u : 𝟙_ C ⟶ B.sphere X Y} (hX : X = X') (hY : Y = Y')
    (η : X' ⟶ Y') (hη : HEq η (ballCell Z u)) :
    ballCell Z (X := X') (Y := Y') (B.castBall hX hY u) = η := by
  subst hX hY
  cases hη
  rw [ballCell_castBall]
  simp

variable (hB : B.toGrayBordisms.IsCoherent) {hB} (h : B.IsDualCoherent)

omit hO in
/-- Identity 3-morphisms of equal 1-morphisms are equal. -/
theorem id₃_id₂_heq {f g : (B.dualOperations Z).Hom₁ a b} (e : f = g) :
    HEq (vec Z (B.idBall (B.id₂ f))) (vec Z (B.idBall (B.id₂ g))) := by
  subst e; rfl

omit hO in
/-- Rewritten inverse balls are inverse. -/
theorem vcompBalls_castBall {X Y X' Y' : f ⟶ g} (hX : X = X') (hY : Y = Y')
    {u : 𝟙_ C ⟶ B.sphere X Y} {v : 𝟙_ C ⟶ B.sphere Y X}
    (h : B.vcompBalls u v = B.idBall X) :
    B.vcompBalls (B.castBall hX hY u) (B.castBall hY hX v) = B.idBall X' := by
  subst hX hY
  simpa [GrayBordisms.castBall] using h

/-- A ball inverse to a rewritten ball gives the inverse of the cell of that ball. -/
theorem inv_of_vcompBalls {X Y X' Y' : f ⟶ g} {u : 𝟙_ C ⟶ B.sphere X Y} (hX : X = X')
    (hY : Y = Y') (i : X' ≅ Y') (hi : HEq i.hom (ballCell Z u))
    {v : 𝟙_ C ⟶ B.sphere Y' X'} (h : B.vcompBalls v (B.castBall hX hY u) = B.idBall Y') :
    ballCell Z v = i.inv := by
  refine eq_inv_of_comp_hom i _ ?_
  rw [← castBall_heq_hom Z hX hY i.hom hi]
  exact (ballCell_vcompBalls Z v _).symm.trans (congrArg (vec Z) h)

/-- The opposite fold of the bordisms is that of the operations. -/
theorem evCell_eq (f : (B.dualOperations Z).Hom₁ a b) :
    B.evCell h.sharp_sharp f = (IsDualCoherent.hasDualLaws Z h).foldData.ev f :=
  congrArg (B.comp₂ · _) (idCell_eq Z _).symm

/-- The Z of the bordisms is that of the operations. -/
theorem zorroCell_eq (f : (B.dualOperations Z).Hom₁ a b) :
    B.zorroCell hB h.sharp_sharp f = (IsDualCoherent.hasDualLaws Z h).foldData.zorro f :=
  congrArg (B.comp₂ _) (congrArg₂ B.comp₂ (idCell_eq Z _).symm
    (congrArg (B.box₂ · (B.id₂ f)) (evCell_eq Z h f)))

omit h in
/-- The straight cell of the bordisms is that of the operations. -/
theorem straightCell_eq (f : (B.dualOperations Z).Hom₁ a b) :
    B.straightCell hB f =
      GrayData.straight (G := grayData (B.dualOperations Z).toGrayOperations) f :=
  (idCell_eq Z _).symm

/-- The laws of the triangulators of the operations. -/
theorem HasTriangulatorEquations.hasTriangulatorLaws (T : B.HasTriangulatorEquations hB h) :
    (B.dualOperations Z).HasTriangulatorLaws (IsDualCoherent.hasDualLaws Z h) where
  zorro_eq f := (T.zorro_eq f).trans (zorroCell_eq Z h f)
  straight_eq f := (T.straight_eq f).trans (straightCell_eq Z f)
  exists_iso := fun {a b} f => by
    obtain ⟨t, ht, ht'⟩ := T.triangulator_invertible f
    let i : @Iso ((B.dualOperations Z).comp₁ f ((B.dualOperations Z).id₁ b) ⟶
        (B.dualOperations Z).comp₁ ((B.dualOperations Z).id₁ a) f) _ (B.zorro f) (B.straight f) :=
      { hom := ballCell Z (B.triangulatorBall f)
        inv := ballCell Z t
        hom_inv_id := (ballCell_vcompBalls Z _ _).symm.trans (congrArg (vec Z) ht)
        inv_hom_id := (ballCell_vcompBalls Z _ _).symm.trans (congrArg (vec Z) ht') }
    exact exists_iso_heq (B := ((B.dualOperations Z).comp₁ f ((B.dualOperations Z).id₁ b) ⟶
      (B.dualOperations Z).comp₁ ((B.dualOperations Z).id₁ a) f))
      ((T.zorro_eq f).trans (zorroCell_eq Z h f))
      ((T.straight_eq f).trans (straightCell_eq Z f)) i
  triangulator_id := fun a => by
    refine (vec_heq_of_comp Z _ _ ?e (T.triangulator_id a ?e)).trans ?_
    · exact congrArg₂ B.sphere
        ((T.zorro_eq _).trans ((zorroCell_eq Z h _).trans
          (GrayData.zorro_id' (grayData (B.dualOperations Z).toGrayOperations)
            (IsDualCoherent.hasDualLaws Z h).foldData a)))
        ((T.straight_eq _).trans ((straightCell_eq Z _).trans
          (GrayData.straight_id (grayData (B.dualOperations Z).toGrayOperations) a)))
    · exact id₃_id₂_heq Z (hO.out.id_comp₁ _)
  triangulator_comp := fun t ht {a b c} f g => by
    let G := grayData (B.dualOperations Z).toGrayOperations
    let D := (IsDualCoherent.hasDualLaws Z h).foldData
    have p₁ : G.obj f (G.obj g (G.obj (D.sharp g) g)) =
        G.obj (G.obj f (G.obj g (D.sharp g))) (G.obj (G.id b) g) :=
      ((G.obj_assoc f _ _).trans (congrArg (G.obj f) ((G.obj_assoc g _ _).trans
        (congrArg (G.obj g) (congrArg (G.obj (D.sharp g)) (G.id_obj g)))))).symm
    have p₂ : G.obj (G.obj f (G.id b)) (G.obj (G.obj (D.sharp f) f) g) =
        G.obj (G.obj f (D.sharp f)) (G.obj f g) :=
      (congrArg (G.obj · (G.obj (G.obj (D.sharp f) f) g)) (G.obj_id f)).trans
        ((congrArg (G.obj f) (G.obj_assoc (D.sharp f) f g)).trans (G.obj_assoc f _ _).symm)
    have hbg := castBall_heq_hom Z ((T.zorro_eq g).trans (zorroCell_eq Z h g))
      ((T.straight_eq g).trans (straightCell_eq Z g)) (t g).hom (ht g)
    have hbf := castBall_heq_hom Z ((T.zorro_eq f).trans (zorroCell_eq Z h f))
      ((T.straight_eq f).trans (straightCell_eq Z f)) (t f).hom (ht f)
    obtain ⟨u, -, hu⟩ := hB.crossing_invertible (B.box₂ (B.id₂ f) (D.ev g))
      (B.box₂ (B.fold f) (B.id₂ g))
    have hinv : ballCell Z u = (G.tens (G.lmap f (D.ev g)) (G.rmap (D.fold f) g)).inv :=
      eq_inv_of_comp_hom (B := ((B.dualOperations Z).comp₁ ((B.dualOperations Z).comp₁ f
          ((B.dualOperations Z).comp₁ g ((B.dualOperations Z).sharp g)))
            ((B.dualOperations Z).comp₁ ((B.dualOperations Z).id₁ b) g) ⟶
          (B.dualOperations Z).comp₁ ((B.dualOperations Z).comp₁ f ((B.dualOperations Z).id₁ b))
            ((B.dualOperations Z).comp₁ ((B.dualOperations Z).comp₁
              ((B.dualOperations Z).sharp f) f)
              g))) _ _ ((ballCell_vcompBalls Z u _).symm.trans (congrArg (vec Z) hu))
    have key := T.triangulator_comp f g (G.obj_assoc f g _) p₁ p₂ (G.obj_assoc f _ g).symm
      (G.obj_assoc _ f g) _ _ _ _ _ _ _ _ _ _ (evCell_eq Z h g).symm (idCell_eq Z _)
      (idCell_eq Z _) (idCell_eq Z _)
      (congrArg₂ B.comp₂ rfl (congrArg (B.comp₂ _) (idCell_eq Z p₁)))
      (congrArg₂ B.comp₂ (idCell_eq Z p₂)
        (congrArg (B.box₂ · (B.id₂ (B.comp₁ f g))) (evCell_eq Z h f).symm))
      ((T.zorro_eq f).trans (zorroCell_eq Z h f)) ((T.straight_eq f).trans (straightCell_eq Z f))
      ((T.zorro_eq g).trans (zorroCell_eq Z h g)) ((T.straight_eq g).trans (straightCell_eq Z g))
      u hu ?e₀ ?e₁ ?e₂ ?e₃
    · have hz := congrArg (ballCell Z) key
      erw [ballCell_castBall, ballCell_vcompBalls, ballCell_hcompBalls_left,
        ballCell_hcompBalls_right, ballCell_castBall, ballCell_vcompBalls,
        ballCell_hcompBalls_left, ballCell_hcompBalls_right, ballCell_castBall,
        ballCell_hcompBalls_left, ballCell_hcompBalls_left, ballCell_hcompBalls_left,
        ballCell_hcompBalls_right] at hz
      erw [ballCell_leftStrip, hbg, ballCell_rightStrip, hbf, hinv] at hz
      refine eq_of_heq ((ht _).trans ((heq_of_eq hz.symm).trans ?_))
      unfold GrayData.FoldData.compTriangulator
      exact chain_heq (B := (B.dualOperations Z).comp₁ ((B.dualOperations Z).comp₁ f g)
          ((B.dualOperations Z).id₁ c) ⟶ (B.dualOperations Z).comp₁ ((B.dualOperations Z).id₁ a)
            ((B.dualOperations Z).comp₁ f g)) _ _ _ _ _ _ _ _ _
        ((T.zorro_eq _).trans (zorroCell_eq Z h _))
        ((T.straight_eq _).trans (straightCell_eq Z _)) rfl rfl HEq.rfl HEq.rfl HEq.rfl
    · exact ((assoc₇ (B := (B.dualOperations Z).Hom₁ a c) _ _ _ _ _ _ _).trans
        (D.zorro_obj f g).symm).trans ((T.zorro_eq _).trans (zorroCell_eq Z h _)).symm
    · exact (D.zorro_exchange f g).symm.trans
        (assoc₇ (B := (B.dualOperations Z).Hom₁ a c) _ _ _ _ _ _ _).symm
    · rfl
    · exact (G.straight_obj f g).trans ((T.straight_eq _).trans (straightCell_eq Z _)).symm
  untwist := fun t ht {a b} f => by
    let G := grayData (B.dualOperations Z).toGrayOperations
    let L := IsDualCoherent.hasDualLaws Z h
    let D := L.foldData
    let s : (B.dualOperations Z).Hom₁ b a := (B.dualOperations Z).sharp f
    have q₄ : G.obj (G.obj (D.sharp f) f) (G.obj (D.sharp f) f) =
        G.obj (D.sharp f) (G.obj (G.obj f (D.sharp f)) f) :=
      (G.obj_assoc _ f _).trans (congrArg (G.obj (D.sharp f)) (G.obj_assoc f _ f).symm)
    obtain ⟨tf, -, htf⟩ := T.triangulator_invertible f
    obtain ⟨tg, -, htg⟩ := T.triangulator_invertible s
    have zf := (T.zorro_eq f).trans (zorroCell_eq Z h f)
    have sf := (T.straight_eq f).trans (straightCell_eq Z f)
    have zs := (T.zorro_eq s).trans (zorroCell_eq Z h s)
    have ss := (T.straight_eq s).trans (straightCell_eq Z s)
    have htf' := vcompBalls_castBall Z sf zf htf
    have htg' := vcompBalls_castBall Z ss zs htg
    have hif := inv_of_vcompBalls Z zf sf (t f) (ht f) htf'
    have his := inv_of_vcompBalls Z zs ss (t s) (ht s) htg'
    obtain ⟨ρ, hρ, -⟩ := h.slide (GrayData.straight (G := G) s) (D.zorro s)
    have hr : ballCell Z (X := (B.dualOperations Z).daggerHom (D.zorro s))
        (Y := (B.dualOperations Z).daggerHom (GrayData.straight (G := G) s))
        (B.castBall ss zs tg ≫ ρ) = (L.rightDuals b a).mate (t s).inv := by
      rw [← his]
      exact (vec_comp Z _ ρ).trans ((unit_comp_eq_iff (L.adjunction _) (L.adjunction _) _ _).1
        (coev_slide Z hρ (ballCell Z (B.castBall ss zs tg)))).symm
    have key := T.untwist f (congrArg (G.obj (D.sharp f)) (G.obj_id f).symm)
      (congrArg (G.obj (D.sharp f)) (G.id_obj f)) (G.id_obj (G.id b)).symm q₄
      (congrArg (G.obj · f) (G.id_obj (D.sharp f)).symm)
      (congrArg (G.obj · f) (G.obj_id (D.sharp f))) _ _ _ _ _ _ _ _ _ _ (idCell_eq Z _)
      (idCell_eq Z _) (idCell_eq Z _)
      (congrArg₂ B.comp₂ (idCell_eq Z q₄) (congrArg (B.comp₂ · _)
        (congrArg (B.box₂ (B.id₂ (B.sharp f)))
          (congrArg (B.box₂ · (B.id₂ f)) (evCell_eq Z h f).symm))))
      (idCell_eq Z _) (idCell_eq Z _) zf sf zs ss _ htf' _ htg' (B.castBall ss zs tg ≫ ρ)
      ((congrArg (B.castBall ss zs tg ≫ ·) hρ).trans (Category.assoc _ _ _).symm) ?l₀ ?l₁ ?l₂ ?l₃
    · have hz := congrArg (ballCell Z) key
      erw [ballCell_castBall, ballCell_vcompBalls, ballCell_hcompBalls_left,
        ballCell_hcompBalls_left, ballCell_hcompBalls_right, ballCell_castBall,
        ballCell_vcompBalls, ballCell_hcompBalls_left, ballCell_hcompBalls_right,
        ballCell_castBall, ballCell_hcompBalls_left, ballCell_hcompBalls_left,
        ballCell_hcompBalls_right] at hz
      erw [ballCell_leftStrip, hif, ballCell_rightStrip, hr] at hz
      exact loop_eq (B := (B.dualOperations Z).id₁ b ⟶
          (B.dualOperations Z).comp₁ ((B.dualOperations Z).sharp f) f) _ _ _ _ hz
    · exact D.fold_straight f
    · exact (D.fold_zorro f).symm
    · exact ((assoc_exchange (B := (B.dualOperations Z).Hom₁ b b) _ _ _ _ _ _).trans
        (D.fold_exchange f)).symm
    · exact D.fold_dual_straight f

omit hO in
/-- The operations of coherent dual bordisms form a linear Gray category with duals. -/
theorem HasTriangulatorEquations.isLinearGrayCategoryWithDuals
    (T : B.HasTriangulatorEquations hB h) :
    (B.dualOperations Z).IsLinearGrayCategoryWithDuals := by
  have : Fact (B.dualOperations Z).toGrayOperations.IsCoherent := ⟨hB.operations Z⟩
  exact (T.hasTriangulatorLaws Z).isLinearGrayCategoryWithDuals

end DualGrayBordisms

end DefectTQFT
