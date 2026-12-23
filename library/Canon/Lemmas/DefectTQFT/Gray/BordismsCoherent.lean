import Canon.Lemmas.DefectTQFT.Gray.Bordisms
import Canon.Lemmas.DefectTQFT.Gray.Builder.Laws

/-!
# Coherent bordisms give coherent operations

A braided monoidal functor to modules turns the equations between Gray bordisms into the
equations between the operations, by functoriality: composition of bordisms becomes substitution
of vectors, and the exchange of the middle two spheres becomes the exchange of two arguments.

## Main results

* `DefectTQFT.GrayBordisms.IsCoherent.operations`: the operations of coherent bordisms are
  coherent.
-/

universe wk w uc v u u₀

open CategoryTheory MonoidalCategory

namespace DefectTQFT

namespace TensorValue

variable {C : Type uc} [Category.{w} C] [MonoidalCategory C] {k : Type wk} [Field k]
  (Z : C ⥤ ModuleCat.{wk} k)

omit [MonoidalCategory C] in
/-- The values at a vector of morphisms into equal objects which correspond are equal. -/
theorem map_heq_of_comp {A N N' : C} (g : A ⟶ N) (g' : A ⟶ N') (e : N = N')
    (h : g ≫ eqToHom e = g') (x : Z.obj A) : HEq (Z.map g x) (Z.map g' x) := by
  subst e h
  simp

variable [Z.Monoidal]

/-- The vectors of morphisms into equal objects which correspond are equal. -/
theorem vec_heq_of_comp {A B : C} (u : 𝟙_ C ⟶ A) (u' : 𝟙_ C ⟶ B) (e : A = B)
    (h : u ≫ eqToHom e = u') : HEq (vec Z u) (vec Z u') := by
  subst e h
  simp

/-- The bilinear maps of morphisms into equal objects which correspond are equal. -/
theorem bilin_heq_of_comp {A B N N' : C} (f : A ⊗ B ⟶ N) (f' : A ⊗ B ⟶ N') (e : N = N')
    (h : f ≫ eqToHom e = f') (x : Z.obj A) (y : Z.obj B) :
    HEq (bilin Z f x y) (bilin Z f' x y) := by
  subst e h
  simp

/-- The value on a pair of vectors is the vector of the composite. -/
theorem bilin_vec_vec {A B N : C} (u : 𝟙_ C ⟶ A) (v : 𝟙_ C ⟶ B) (f : A ⊗ B ⟶ N) :
    bilin Z f (vec Z u) (vec Z v) = vec Z ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ f) := by
  rw [bilin_vec_left Z u f ((λ_ _).inv ≫ (u ▷ B) ≫ f) (by simp), ← vec_comp]
  congr 1
  rw [tensorHom_def', Category.assoc, leftUnitor_inv_naturality_assoc]

/-- Filling the second slot with a vector. -/
theorem bilin_right_vec {A B N : C} (u : 𝟙_ C ⟶ B) (f : A ⊗ B ⟶ N) (x : Z.obj A) :
    bilin Z f x (vec Z u) = Z.map ((ρ_ A).inv ≫ (A ◁ u) ≫ f) x :=
  bilin_vec_right Z u f _ (by simp) x

/-- Filling the first slot with a vector. -/
theorem bilin_left_vec {A B N : C} (u : 𝟙_ C ⟶ A) (f : A ⊗ B ⟶ N) (y : Z.obj B) :
    bilin Z f (vec Z u) y = Z.map ((λ_ B).inv ≫ (u ▷ B) ≫ f) y :=
  bilin_vec_left Z u f _ (by simp) y

/-- Following a bilinear map by filling the second slot of another with a vector. -/
theorem bilin_bilin_right_vec {A B P D N : C} (u : 𝟙_ C ⟶ D) (g : A ⊗ B ⟶ P) (f : P ⊗ D ⟶ N)
    (x : Z.obj A) (y : Z.obj B) :
    bilin Z f (bilin Z g x y) (vec Z u) = bilin Z (g ≫ (ρ_ P).inv ≫ (P ◁ u) ≫ f) x y := by
  rw [bilin_right_vec, bilin_comp]

/-- Following a bilinear map by filling the first slot of another with a vector. -/
theorem bilin_bilin_left_vec {A B P D N : C} (u : 𝟙_ C ⟶ D) (g : A ⊗ B ⟶ P) (f : D ⊗ P ⟶ N)
    (x : Z.obj A) (y : Z.obj B) :
    bilin Z f (vec Z u) (bilin Z g x y) = bilin Z (g ≫ (λ_ P).inv ≫ (u ▷ P) ≫ f) x y := by
  rw [bilin_left_vec, bilin_comp]

end TensorValue

open TensorValue

namespace GrayBordisms

variable {C : Type uc} [Category.{w} C] [MonoidalCategory C]

/-- Spheres of equal cells are equal. -/
theorem sphere_congr (B : GrayBordisms.{w, uc, v, u, u₀} C) {a b : B.Obj} {f g f' g' : B.Hom₁ a b}
    (hf : f = f') (hg : g = g') {X Y : B.Hom₂ f g} {X' Y' : B.Hom₂ f' g'} (hX : HEq X X')
    (hY : HEq Y Y') : B.sphere X Y = B.sphere X' Y' := by
  subst hf hg
  cases hX; cases hY
  rfl

/-- The composites of equal cells are equal. -/
theorem comp₂_congr (B : GrayBordisms.{w, uc, v, u, u₀} C) {a b : B.Obj}
    {f g h F G H : B.Hom₁ a b} (hf : f = F) (hg : g = G) (hh : h = H) {X : B.Hom₂ f g}
    {X' : B.Hom₂ F G} (hX : HEq X X') {Y : B.Hom₂ g h} {Y' : B.Hom₂ G H} (hY : HEq Y Y') :
    HEq (B.comp₂ X Y) (B.comp₂ X' Y') := by
  subst hf hg hh
  cases hX; cases hY
  rfl

variable [BraidedCategory C] {B : GrayBordisms.{w, uc, v, u, u₀} C} {k : Type wk} [Field k]
  (Z : C ⥤ ModuleCat.{wk} k) [Z.Braided]

/-- A vertical composite of vectors, with the source of the second rewritten, is a vector. -/
theorem comp₃_castSource {a b : B.Obj} {f g : B.Hom₁ a b} {W X X' Y : B.Hom₂ f g} (h : X = X')
    {A A' : C} {u : 𝟙_ C ⟶ B.sphere W X'} {l : 𝟙_ C ⟶ A} {p : A ⟶ A'}
    {q : A' ⟶ B.sphere X Y} {x : Z.obj (B.sphere W X')} {y : Z.obj (B.sphere X Y)}
    (hx : x = vec Z u) (hy : y = vec Z (l ≫ p ≫ q)) :
    (B.operations Z).comp₃ x ((B.operations Z).castSource h y) =
      vec Z ((λ_ _).inv ≫
        (u ⊗ₘ (l ≫ p ≫ q ≫ eqToHom (congrArg (fun V => B.sphere V Y) h))) ≫ B.vcomp) := by
  subst h hx hy
  simp only [eqToHom_refl, Category.comp_id]
  exact bilin_vec_vec Z u _ B.vcomp

/-- A Gray product with two identities on the right, reassociated. -/
theorem IsCoherent.box₂_box₂_id (h : B.IsCoherent) {a b c d : B.Obj} {f f' : B.Hom₁ a b}
    (X : B.Hom₂ f f') (g : B.Hom₁ b c) (g' : B.Hom₁ c d) :
    HEq (B.box₂ (B.box₂ X (B.id₂ g)) (B.id₂ g')) (B.box₂ X (B.id₂ (B.comp₁ g g'))) :=
  (h.box₂_assoc _ _ _).trans (heq_of_eq (congrArg (B.box₂ X) (h.box₂_id g g')))

/-- A Gray product with two identities on the left, reassociated. -/
theorem IsCoherent.box₂_id_box₂ (h : B.IsCoherent) {a b c d : B.Obj} (f : B.Hom₁ a b)
    (g : B.Hom₁ b c) {g' g'' : B.Hom₁ c d} (W : B.Hom₂ g' g'') :
    HEq (B.box₂ (B.id₂ (B.comp₁ f g)) W) (B.box₂ (B.id₂ f) (B.box₂ (B.id₂ g) W)) :=
  (heq_of_eq (congrArg (B.box₂ · W) (h.box₂_id f g).symm)).trans (h.box₂_assoc _ _ _)

/-- The operations of coherent bordisms are coherent. -/
theorem IsCoherent.operations (h : B.IsCoherent) : (B.operations Z).IsCoherent where
  id_comp₁ := h.id_comp₁
  comp₁_id := h.comp₁_id
  comp₁_assoc := h.comp₁_assoc
  id_comp₂ := h.id_comp₂
  comp₂_id := h.comp₂_id
  comp₂_assoc := h.comp₂_assoc
  box₂_eq := h.box₂_eq
  box₂_id := h.box₂_id
  box₂_comp_id := h.box₂_comp_id
  box₂_id_comp := h.box₂_id_comp
  box₂_assoc := h.box₂_assoc
  id_box₂ := h.id_box₂
  box₂_id₁ := h.box₂_id₁
  id_comp₃ φ := (bilin_vec_left Z _ _ (𝟙 _)
    (h.id_vcomp.trans (Category.comp_id _).symm) φ).trans (by simp; rfl)
  comp₃_id φ := (bilin_vec_right Z _ _ (𝟙 _)
    (h.vcomp_id.trans (Category.comp_id _).symm) φ).trans (by simp; rfl)
  comp₃_assoc φ ψ χ := bilin_bilin Z _ _ _ _ h.vcomp_assoc φ ψ χ
  hcomp₃_assoc φ ψ χ := by
    refine (bilin_heq_of_comp Z B.hcomp _ ?e1 rfl _ χ).trans
      (heq_of_eq (bilin_bilin Z _ _ _ _ (h.hcomp_assoc ?e1) φ ψ χ))
    exact sphere_congr B rfl rfl (heq_of_eq (h.comp₂_assoc _ _ _))
      (heq_of_eq (h.comp₂_assoc _ _ _))
  id_hcomp₃ φ := by
    refine (bilin_heq_of_comp Z B.hcomp _ ?e2 rfl _ φ).trans
      (heq_of_eq ((bilin_vec_left Z _ _ (𝟙 _)
        ((h.id_hcomp ?e2).trans (Category.comp_id _).symm) φ).trans (by simp; rfl)))
    exact sphere_congr B rfl rfl (heq_of_eq (h.id_comp₂ _)) (heq_of_eq (h.id_comp₂ _))
  hcomp₃_id φ := by
    refine (bilin_heq_of_comp Z B.hcomp _ ?e3 rfl φ _).trans
      (heq_of_eq ((bilin_vec_right Z _ _ (𝟙 _)
        ((h.hcomp_id ?e3).trans (Category.comp_id _).symm) φ).trans (by simp; rfl)))
    exact sphere_congr B rfl rfl (heq_of_eq (h.comp₂_id _)) (heq_of_eq (h.comp₂_id _))
  hcomp₃_id_id X Y := (bilin_vec_vec Z _ _ _).trans (congrArg (vec Z) (h.hcomp_idBall X Y))
  interchange φ φ' ψ ψ' := bilin_interchange Z _ _ _ _ _ _ h.interchange φ φ' ψ ψ'
  box₃_eq φ ψ := by
    refine (bilin_heq_of_comp Z B.box _ ?e4 (h.box_eq ?e4) φ ψ).trans (heq_of_eq
      ((bilin_tensorHom Z _ _ _ φ ψ).trans (congrArg₂ (fun x y => bilin Z B.hcomp x y)
        (bilin_right_vec Z _ _ φ).symm (bilin_left_vec Z _ _ ψ).symm)))
    exact sphere_congr B rfl rfl (heq_of_eq (h.box₂_eq _ _)) (heq_of_eq (h.box₂_eq _ _))
  box₃_id_id X Y := (bilin_vec_vec Z _ _ _).trans (congrArg (vec Z) (h.box_idBall X Y))
  box₃_comp φ φ' ψ ψ' := bilin_interchange Z _ _ _ _ _ _ h.box_vcomp φ φ' ψ ψ'
  box₃_hcomp_id φ χ g := by
    refine (heq_of_eq (bilin_bilin_right_vec Z _ _ _ φ χ)).trans
      ((bilin_heq_of_comp Z _ _ ?e5 ((Category.assoc _ _ _).trans (h.hcomp_rightStrip g ?e5))
        φ χ).trans (heq_of_eq ((bilin_tensorHom Z _ _ _ φ χ).trans
          (congrArg₂ (fun x y => bilin Z B.hcomp x y)
            (bilin_right_vec Z _ _ φ).symm (bilin_right_vec Z _ _ χ).symm))))
    exact sphere_congr B rfl rfl (heq_of_eq (h.box₂_comp_id _ _ g))
      (heq_of_eq (h.box₂_comp_id _ _ g))
  box₃_id_hcomp f _ _ _ _ _ _ _ ψ χ := by
    refine (heq_of_eq (bilin_bilin_left_vec Z _ _ _ ψ χ)).trans
      ((bilin_heq_of_comp Z _ _ ?e6 ((Category.assoc _ _ _).trans (h.hcomp_leftStrip f ?e6))
        ψ χ).trans (heq_of_eq ((bilin_tensorHom Z _ _ _ ψ χ).trans
          (congrArg₂ (fun x y => bilin Z B.hcomp x y)
            (bilin_left_vec Z _ _ ψ).symm (bilin_left_vec Z _ _ χ).symm))))
    exact sphere_congr B rfl rfl (heq_of_eq (h.box₂_id_comp f _ _))
      (heq_of_eq (h.box₂_id_comp f _ _))
  box₃_assoc φ ψ χ := by
    refine (bilin_heq_of_comp Z B.box _ ?e7 rfl _ χ).trans
      (heq_of_eq (bilin_bilin Z _ _ _ _ (h.box_assoc ?e7) φ ψ χ))
    exact sphere_congr B (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _) (h.box₂_assoc _ _ _)
      (h.box₂_assoc _ _ _)
  id_box₃ φ := by
    refine (heq_of_eq (bilin_left_vec Z _ _ φ)).trans
      ((map_heq_of_comp Z _ _ ?e8 (h.leftStrip_id₁ ?e8) φ).trans (heq_of_eq (by simp; rfl)))
    exact sphere_congr B (h.id_comp₁ _) (h.id_comp₁ _) (h.id_box₂ _) (h.id_box₂ _)
  box₃_id₁ φ := by
    refine (heq_of_eq (bilin_right_vec Z _ _ φ)).trans
      ((map_heq_of_comp Z _ _ ?e9 (h.rightStrip_id₁ ?e9) φ).trans (heq_of_eq (by simp; rfl)))
    exact sphere_congr B (h.comp₁_id _) (h.comp₁_id _) (h.box₂_id₁ _) (h.box₂_id₁ _)
  tensorator_invertible X Y := by
    obtain ⟨t, ht, ht'⟩ := h.crossing_invertible X Y
    exact ⟨vec Z t, (bilin_vec_vec Z _ _ _).trans (congrArg (vec Z) ht),
      (bilin_vec_vec Z _ _ _).trans (congrArg (vec Z) ht')⟩
  tensorator_natural φ ψ :=
    ((bilin_right_vec Z _ _ _).trans ((congrArg (Z.map _)
        ((congrArg₂ (fun x y => bilin Z B.hcomp x y) (bilin_right_vec Z _ _ φ)
          (bilin_left_vec Z _ _ ψ)).trans (bilin_tensorHom Z _ _ _ φ ψ).symm)).trans
        (bilin_comp Z _ _ φ ψ).symm)).trans
      (((congrArg (fun m => bilin Z m φ ψ) ((Category.assoc _ _ _).trans
          ((h.crossing_natural _ _ _ _).trans
            (congrArg ((β_ _ _).hom ≫ ·) (Category.assoc _ _ _).symm)))).trans
          ((bilin_braiding Z _ φ ψ).trans (bilin_comp Z _ _ ψ φ))).trans
        ((congrArg (Z.map _) ((bilin_tensorHom Z _ _ _ ψ φ).trans
            (congrArg₂ (fun x y => bilin Z B.hcomp x y) (bilin_left_vec Z _ _ ψ).symm
              (bilin_right_vec Z _ _ φ).symm))).trans (bilin_left_vec Z _ _ _).symm))
  tensorator_id_left f _ _ Y := by
    refine vec_heq_of_comp Z _ _ ?e10 (h.crossing_id_left f Y ?e10)
    exact sphere_congr B rfl rfl
      (heq_of_eq ((congrArg (B.comp₂ · _) (h.box₂_id f _)).trans (h.id_comp₂ _)))
      (heq_of_eq ((congrArg (B.comp₂ _) (h.box₂_id f _)).trans (h.comp₂_id _)))
  tensorator_id_right X g := by
    refine vec_heq_of_comp Z _ _ ?e11 (h.crossing_id_right X g ?e11)
    exact sphere_congr B rfl rfl
      (heq_of_eq ((congrArg (B.comp₂ _) (h.box₂_id _ g)).trans (h.comp₂_id _)))
      (heq_of_eq ((congrArg (B.comp₂ · _) (h.box₂_id _ g)).trans (h.id_comp₂ _)))
  tensorator_comp_left X X' Y := by
    refine HEq.trans (vec_heq_of_comp Z _ _ ?e12 (h.crossing_comp_left X X' Y ?e12))
      (heq_of_eq (comp₃_castSource Z _ (bilin_vec_vec Z _ _ _) (bilin_vec_vec Z _ _ _)).symm)
    exact sphere_congr B rfl rfl
      (heq_of_eq ((congrArg (B.comp₂ · _) (h.box₂_comp_id _ _ _)).trans (h.comp₂_assoc _ _ _)))
      (heq_of_eq
        ((congrArg (B.comp₂ _) (h.box₂_comp_id _ _ _)).trans (h.comp₂_assoc _ _ _).symm))
  tensorator_comp_right X Y Y' := by
    refine HEq.trans (vec_heq_of_comp Z _ _ ?e13 (h.crossing_comp_right X Y Y' ?e13))
      (heq_of_eq (comp₃_castSource Z _ (bilin_vec_vec Z _ _ _) (bilin_vec_vec Z _ _ _)).symm)
    exact sphere_congr B rfl rfl
      (heq_of_eq
        ((congrArg (B.comp₂ _) (h.box₂_id_comp _ _ _)).trans (h.comp₂_assoc _ _ _).symm))
      (heq_of_eq ((congrArg (B.comp₂ · _) (h.box₂_id_comp _ _ _)).trans (h.comp₂_assoc _ _ _)))
  tensorator_box_left X g _ _ W := by
    refine vec_heq_of_comp Z _ _ ?e14 (h.crossing_box_left X g W ?e14)
    exact sphere_congr B (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _)
      (comp₂_congr B (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _)
        (h.box₂_box₂_id _ _ _) (h.box₂_id_box₂ _ _ _))
      (comp₂_congr B (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _)
        (h.box₂_id_box₂ _ _ _) (h.box₂_box₂_id _ _ _))
  tensorator_box_middle f _ _ Y _ _ W := by
    refine (vec_heq_of_comp Z _ _ ?e15 (h.crossing_box_middle f Y W ?e15)).trans
      (heq_of_eq ((bilin_left_vec Z _ _ _).trans (vec_comp Z _ _).symm).symm)
    exact sphere_congr B (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _)
      ((comp₂_congr B (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _)
        (h.box₂_assoc _ _ _) (h.box₂_id_box₂ _ _ _)).trans (heq_of_eq (h.box₂_id_comp _ _ _).symm))
      ((comp₂_congr B (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _)
        (h.box₂_id_box₂ _ _ _) (h.box₂_assoc _ _ _)).trans (heq_of_eq (h.box₂_id_comp _ _ _).symm))
  tensorator_box_right X _ _ Y g := by
    refine (heq_of_eq ((bilin_right_vec Z _ _ _).trans (vec_comp Z _ _).symm)).trans
      (vec_heq_of_comp Z _ _ ?e16 ((Category.assoc _ _ _).trans (h.crossing_box_right X Y g ?e16)))
    exact sphere_congr B (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _)
      ((heq_of_eq (h.box₂_comp_id _ _ _)).trans
        (comp₂_congr B (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _)
          (h.box₂_box₂_id _ _ _) (h.box₂_assoc _ _ _)))
      ((heq_of_eq (h.box₂_comp_id _ _ _)).trans
        (comp₂_congr B (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _)
          (h.box₂_assoc _ _ _) (h.box₂_box₂_id _ _ _)))

end GrayBordisms

end DefectTQFT
