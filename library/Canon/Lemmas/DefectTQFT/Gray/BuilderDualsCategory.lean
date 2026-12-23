import Canon.Lemmas.DefectTQFT.Gray.BuilderDuals

/-!
# Duals of the Gray category of data with folds

Strictly pivotal structures compatible with the whiskerings, folds and triangulators satisfying
the two coherence equations of `DefectTQFT.GrayData.FoldData` give duals of the Gray category of
`DefectTQFT.GrayData`.

## Main definitions

* `DefectTQFT.GrayData.FoldData.duals`: the duals.
-/

universe w v u u₀

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace DefectTQFT.GrayData.FoldData

open Pasting

section Congr

variable {B : Type u} [Bicategory.{w, v} B] {x y : B}

/-- Three cells joined by an identification agree with three equal cells joined by identifications,
so the first two can be joined. -/
theorem exists_three_cells_heq {α₀ α₁ : x ⟶ y} {α : α₀ ⟶ α₁} {s₁ t₁ s₂ t₂ t₃ : x ⟶ y}
    {s₁' t₁' s₂' t₂' t₃' : x ⟶ y} {η₁ : s₁ ⟶ t₁} {η₂ : s₂ ⟶ t₂} {η₃ : t₂ ⟶ t₃}
    {η₁' : s₁' ⟶ t₁'} {η₂' : s₂' ⟶ t₂'} {η₃' : t₂' ⟶ t₃'} {β₀ : x ⟶ y} {β : β₀ ⟶ α₁}
    {e₀ : β₀ = s₁'} {e₁ : t₁' = s₂'} {e₂ : t₃' = α₁} (p₀ : α₀ = β₀) (hβ : HEq α β)
    (p₁ : s₁ = s₁') (q₁ : t₁ = t₁') (p₂ : s₂ = s₂') (q₂ : t₂ = t₂')
    (q₃ : t₃ = t₃') (h₁ : HEq η₁ η₁') (h₂ : HEq η₂ η₂') (h₃ : HEq η₃ η₃')
    (hα : β = eqToHom e₀ ≫ η₁' ≫ eqToHom e₁ ≫ η₂' ≫ η₃' ≫ eqToHom e₂) :
    ∃ h : t₁ = s₂, HEq α (η₁ ≫ eqToHom h ≫ η₂ ≫ η₃) := by
  subst p₁ q₁ p₂ q₂ q₃ e₀ e₁ e₂ p₀
  cases hβ; cases h₁; cases h₂; cases h₃
  exact ⟨rfl, heq_of_eq (hα.trans (by simp))⟩

/-- As `exists_three_cells_heq`, for three cells joined by two identifications. -/
theorem exists_loop_cells_heq {α₀ : x ⟶ y} {s₁ t₁ s₂ t₂ s₃ t₃ : x ⟶ y}
    {s₁' t₁' s₂' t₂' s₃' t₃' : x ⟶ y} {η₁ : s₁ ⟶ t₁} {η₂ : s₂ ⟶ t₂} {η₃ : s₃ ⟶ t₃}
    {η₁' : s₁' ⟶ t₁'} {η₂' : s₂' ⟶ t₂'} {η₃' : s₃' ⟶ t₃'} {e₀ : α₀ = s₁'} {e₁ : t₁' = s₂'}
    {e₂ : t₂' = s₃'} {e₃ : t₃' = α₀} (p₁ : s₁ = s₁') (q₁ : t₁ = t₁') (p₂ : s₂ = s₂')
    (q₂ : t₂ = t₂') (p₃ : s₃ = s₃') (q₃ : t₃ = t₃') (h₁ : HEq η₁ η₁') (h₂ : HEq η₂ η₂')
    (h₃ : HEq η₃ η₃')
    (hα : eqToHom e₀ ≫ η₁' ≫ eqToHom e₁ ≫ η₂' ≫ eqToHom e₂ ≫ η₃' ≫ eqToHom e₃ = 𝟙 α₀) :
    ∃ (h : t₁ = s₂) (h' : t₂ = s₃),
      HEq (𝟙 α₀) (η₁ ≫ eqToHom h ≫ η₂ ≫ eqToHom h' ≫ η₃) := by
  subst p₁ q₁ p₂ q₂ p₃ q₃ e₀ e₁ e₂ e₃
  cases h₁; cases h₂; cases h₃
  exact ⟨rfl, rfl, heq_of_eq (hα.symm.trans (by simp))⟩

variable [Bicategory.Strict B] {z t : B}

/-- Composites of three equal 1-morphisms, bracketed in either way, are equal. -/
theorem comp₃_congr {P P' : x ⟶ y} (hP : P = P') {f f' : y ⟶ z} (hf : f = f') {Q Q' : z ⟶ t}
    (hQ : Q = Q') : (P ≫ f) ≫ Q = P' ≫ f' ≫ Q' := by
  subst hP hf hQ
  exact Strict.assoc _ _ _

/-- The two bracketings of a cell whiskered on both sides, with equal parts, are equal. -/
theorem whisker_both_heq {P P' : x ⟶ y} (hP : P = P') {f g f' g' : y ⟶ z} (hf : f = f')
    (hg : g = g') {Q Q' : z ⟶ t} (hQ : Q = Q') {σ : f ⟶ g} {σ' : f' ⟶ g'} (hσ : HEq σ σ') :
    HEq ((P ◁ σ) ▷ Q) (P' ◁ (σ' ▷ Q')) := by
  subst hP hf hg hQ
  cases hσ
  simp only [whisker_assoc, Strict.associator_eqToIso (B := B), eqToIso.hom, eqToIso.inv]
  exact Pasting.conj_eqToHom_heq _ _ _

end Congr

variable {G : GrayData.{w, v, u, u₀}} (D : G.FoldData) {a b c : G.Obj}

/-- The Z in the Gray category of the data is the Z of the data. -/
theorem grayCategory_zorro (f : G.Hom a b) :
    G.grayCategory.zorro D.pivotal D.sharp D.fold D.sharp_sharp f = D.zorro f :=
  congrArg₂ (· ≫ eqToHom (G.obj_assoc f (D.sharp f) f).symm ≫ ·) (G.map_right f (D.fold f))
    (G.map_left (D.ev f) f)

/-- The product with an identity behind commutes with the duals. -/
theorem map_left_dual {f f' : G.Hom a b} (X : f ⟶ f') (g : G.Hom b c) :
    (G.comp a b c).map ((D.pivotal a b).dual X ×ₘ 𝟙 g) =
      (D.pivotal a c).dual ((G.comp a b c).map (X ×ₘ 𝟙 g)) :=
  (G.map_left _ g).trans ((D.rmap_dual X g).trans
    (congrArg (D.pivotal a c).dual (G.map_left X g).symm))

/-- The product with an identity in front commutes with the duals. -/
theorem map_right_dual (f : G.Hom a b) {g g' : G.Hom b c} (Y : g ⟶ g') :
    (G.comp a b c).map (𝟙 f ×ₘ (D.pivotal b c).dual Y) =
      (D.pivotal a c).dual ((G.comp a b c).map (𝟙 f ×ₘ Y)) :=
  (G.map_right f _).trans ((D.lmap_dual f Y).trans
    (congrArg (D.pivotal a c).dual (G.map_right f Y).symm))

/-- The inverse tensorator of equal 2-morphisms is the inverse interchange. -/
theorem tensorator_inv_heq {f f' : G.Hom a b} {g g' : G.Hom b c} {X X' : f ⟶ f'} {Y Y' : g ⟶ g'}
    (hX : X = X') (hY : Y = Y') :
    HEq (G.grayCategory.tensorator X Y).inv (G.tens X' Y').inv := by
  subst hX hY
  rw [G.tensorator_inv]
  exact conj_eqToHom_heq _ _ _

/-- The tensorator is the interchange. -/
theorem tensorator_hom_heq {f f' : G.Hom a b} {g g' : G.Hom b c} (X : f ⟶ f') (Y : g ⟶ g') :
    HEq (G.grayCategory.tensorator X Y).hom (G.tens X Y).hom :=
  (heq_of_eq (G.tensorator_hom X Y)).trans (conj_eqToHom_heq _ _ _)

/-- A right whiskered 3-morphism over equal boundaries, in the Gray category of the data. -/
theorem map₂_left_heq {f f' : G.Hom a b} {X X' X₁ X₁' : f ⟶ f'} (h : X = X₁) (h' : X' = X₁')
    {η : X ⟶ X'} {η₁ : X₁ ⟶ X₁'} (hη : HEq η η₁) (g : G.Hom b c) :
    HEq ((G.comp a b c).map₂ (f := X ×ₘ 𝟙 g) (g := X' ×ₘ 𝟙 g) (η ×ₘ 𝟙 (𝟙 g))) (G.rmap₂ η₁ g) := by
  subst h h'
  cases hη
  rw [G.map₂_left]
  exact conj_eqToHom_heq _ _ _

/-- A left whiskered 3-morphism over equal boundaries, in the Gray category of the data. -/
theorem map₂_right_heq (f : G.Hom a b) {g g' : G.Hom b c} {Y Y' Y₁ Y₁' : g ⟶ g'} (h : Y = Y₁)
    (h' : Y' = Y₁') {θ : Y ⟶ Y'} {θ₁ : Y₁ ⟶ Y₁'} (hθ : HEq θ θ₁) :
    HEq ((G.comp a b c).map₂ (f := 𝟙 f ×ₘ Y) (g := 𝟙 f ×ₘ Y') (𝟙 (𝟙 f) ×ₘ θ)) (G.lmap₂ f θ₁) := by
  subst h h'
  cases hθ
  rw [G.map₂_right]
  exact conj_eqToHom_heq _ _ _

/-- Mates of equal 3-morphisms are equal. -/
theorem mate_heq {f f' : G.Hom a b} {X X' X₁ X₁' : f ⟶ f'} (h : X = X₁) (h' : X' = X₁')
    {η : X ⟶ X'} {η₁ : X₁ ⟶ X₁'} (hη : HEq η η₁) :
    HEq ((D.pivotal a b).toRightDuals.mate η) ((D.pivotal a b).toRightDuals.mate η₁) := by
  subst h h'
  cases hη
  rfl

/-- The fold of a product, in the Gray category of the data. -/
theorem fold_obj_map (f : G.Hom a b) (g : G.Hom b c) :
    HEq (D.fold (G.obj f g))
      (D.fold g ≫ eqToHom (congrArg (G.obj (D.sharp g)) (G.id_obj g).symm) ≫
        (G.comp c b c).map (𝟙 (D.sharp g) ×ₘ (G.comp b b c).map (D.fold f ×ₘ 𝟙 g))) := by
  rw [G.map_right, G.map_left]
  exact D.fold_obj f g

variable (tri : ∀ {a b : G.Obj} (f : G.Hom a b), D.zorro f ≅ straight f)

/-- The triangulator of the Gray category of the data. -/
def triangulatorIso (f : G.Hom a b) :
    G.grayCategory.zorro D.pivotal D.sharp D.fold D.sharp_sharp f ≅ straight f :=
  eqToIso (D.grayCategory_zorro f) ≪≫ tri f

/-- The triangulator in the Gray category is the given one. -/
theorem triangulatorIso_hom_heq (f : G.Hom a b) :
    HEq (D.triangulatorIso tri f).hom (tri f).hom :=
  eqToHom_comp_heq _ (D.grayCategory_zorro f)

/-- The inverse triangulator in the Gray category is the inverse of the given one. -/
theorem triangulatorIso_inv_heq (f : G.Hom a b) :
    HEq (D.triangulatorIso tri f).inv (tri f).inv :=
  comp_eqToHom_heq _ (D.grayCategory_zorro f).symm

/-- The duals of the Gray category of the data. -/
def duals (tri_id : ∀ a : G.Obj, (tri (G.id a)).hom = eqToHom (D.zorro_id a))
    (tri_comp : ∀ {a b c : G.Obj} (f : G.Hom a b) (g : G.Hom b c),
      (tri (G.obj f g)).hom = D.compTriangulator tri f g)
    (untwist : ∀ {a b : G.Obj} (f : G.Hom a b), D.twistLoop tri f = 𝟙 (D.fold f)) :
    G.grayCategory.Duals where
  pivotal := D.pivotal
  compLeft_pivotal := fun {_ _} _ f {_ _} Y => D.map_right_dual f Y
  compRight_pivotal := fun _ {_ _} g {_ _} X => D.map_left_dual X g
  sharp := D.sharp
  fold := D.fold
  sharp_sharp := D.sharp_sharp
  triangulator := D.triangulatorIso tri
  sharp_id := D.sharp_id
  fold_id := D.fold_id
  triangulator_id := fun (a : G.Obj) => (D.triangulatorIso_hom_heq tri (G.id a)).trans
    ((heq_of_eq (tri_id a)).trans ((eqToHom_heq (G.obj_id _) (G.id_obj _) (D.zorro_id a) rfl
      ((heq_of_eq (D.zorro_id a)).trans
        (eqToHom_heq_eqToHom (G.obj_id _) (G.id_obj _) _ rfl))).trans
        (heq_of_eq (eqToHom_refl _ _))))
  sharp_comp := D.sharp_obj
  fold_comp := D.fold_obj_map
  triangulator_comp := fun {a b c : G.Obj} (f : G.Hom a b) (g : G.Hom b c) => by
    have hX : (G.comp a b b).map (𝟙 f ×ₘ D.ev g) = G.lmap f (D.ev g) := G.map_right f _
    have hY : (G.comp b b c).map (D.fold f ×ₘ 𝟙 g) = G.rmap (D.fold f) g := G.map_left _ g
    have hT : (G.comp a b c).map (𝟙 f ×ₘ (G.comp b c c).map (𝟙 g ×ₘ D.fold g)) =
        G.lmap f (G.lmap g (D.fold g)) :=
      (G.map_right f _).trans (congrArg (G.lmap f) (G.map_right g _))
    have hE : (G.comp a a c).map (D.ev f ×ₘ 𝟙 (G.obj f g)) = G.rmap (D.ev f) (G.obj f g) :=
      G.map_left _ _
    have hP := congrArg (eqToHom (G.obj_assoc f g (G.id c)) ≫ · ≫
      eqToHom (by rw [G.obj_assoc, G.obj_assoc, G.id_obj] :
        G.obj f (G.obj g (G.obj (D.sharp g) g)) =
          G.obj (G.obj f (G.obj g (D.sharp g))) (G.obj (G.id b) g))) hT
    have hQ := congrArg (eqToHom (by rw [G.obj_id, G.obj_assoc, G.obj_assoc] :
        G.obj (G.obj f (G.id b)) (G.obj (G.obj (D.sharp f) f) g) =
          G.obj (G.obj f (D.sharp f)) (G.obj f g)) ≫ ·) hE
    have hs := congrArg₂ (· ≫ ·)
      ((G.map_right (G.obj f (G.obj g (D.sharp g))) _).trans (congrArg (G.lmap _) hY))
      ((G.map_left _ (G.obj (G.obj (D.sharp f) f) g)).trans (congrArg (G.rmap · _) hX))
    have ht := congrArg₂ (· ≫ ·)
      ((G.map_left _ (G.obj (G.id b) g)).trans (congrArg (G.rmap · _) hX))
      ((G.map_right (G.obj f (G.id b)) _).trans (congrArg (G.lmap _) hY))
    have hzg := (G.map_right f (G.grayCategory.zorro D.pivotal D.sharp D.fold D.sharp_sharp g :
      G.obj g (G.id c) ⟶ G.obj (G.id b) g)).trans (congrArg (G.lmap f) (D.grayCategory_zorro g))
    have hzf := (G.map_left (G.grayCategory.zorro D.pivotal D.sharp D.fold D.sharp_sharp f :
      G.obj f (G.id b) ⟶ G.obj (G.id a) f) g).trans
        (congrArg (G.rmap · g) (D.grayCategory_zorro f))
    have hsg := G.map_right f (straight g)
    have hsf := G.map_left (straight f) g
    let right₀ := fun (B : G.obj (G.obj f (G.id b)) g ⟶ G.obj (G.obj (G.id a) f) g) =>
      eqToHom (G.obj_assoc f (G.id b) g).symm ≫ B ≫ eqToHom (G.obj_assoc (G.id a) f g)
    let pair₀ := fun (A : G.obj f (G.obj g (G.id c)) ⟶ G.obj f (G.obj (G.id b) g))
      (B : G.obj (G.obj f (G.id b)) g ⟶ G.obj (G.obj (G.id a) f) g) => A ≫ right₀ B
    let pair := fun (A : G.obj f (G.obj g (G.id c)) ⟶ G.obj f (G.obj (G.id b) g))
      (B : G.obj (G.obj f (G.id b)) g ⟶ G.obj (G.obj (G.id a) f) g) =>
      eqToHom (G.obj_assoc f g (G.id c)) ≫ pair₀ A B
    refine exists_three_cells_heq (B := G.Hom a c) (D.grayCategory_zorro _)
      (D.triangulatorIso_hom_heq tri _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (tri_comp f g)
    · exact comp₃_congr (B := G.Hom a c) hP hs hQ
    · exact comp₃_congr (B := G.Hom a c) hP ht hQ
    · exact congrArg₂ pair hzg hzf
    · exact congrArg₂ pair hsg hzf
    · exact congrArg₂ pair hsg hsf
    · exact whisker_both_heq (B := G.Hom a c) hP hs ht hQ (tensorator_inv_heq hX hY)
    · exact whiskerLeft_heq (B := G.Hom a c) rfl rfl rfl HEq.rfl
        (heq_of_eq (congrArg₂ pair₀ hzg hzf)) (heq_of_eq (congrArg₂ pair₀ hsg hzf))
        (whiskerRight_heq (B := G.Hom a c) rfl rfl rfl (heq_of_eq hzg) (heq_of_eq hsg)
          (map₂_right_heq f (D.grayCategory_zorro g) rfl (D.triangulatorIso_hom_heq tri g))
          (heq_of_eq (congrArg right₀ hzf)))
    · exact whiskerLeft_heq (B := G.Hom a c) rfl rfl rfl HEq.rfl
        (heq_of_eq (congrArg₂ pair₀ hsg hzf)) (heq_of_eq (congrArg₂ pair₀ hsg hsf))
        (whiskerLeft_heq (B := G.Hom a c) rfl rfl rfl (heq_of_eq hsg)
          (heq_of_eq (congrArg right₀ hzf)) (heq_of_eq (congrArg right₀ hsf))
          (whiskerLeft_heq (B := G.Hom a c) rfl rfl rfl HEq.rfl
            (heq_of_eq (congrArg (· ≫ eqToHom (G.obj_assoc (G.id a) f g)) hzf))
            (heq_of_eq (congrArg (· ≫ eqToHom (G.obj_assoc (G.id a) f g)) hsf))
            (whiskerRight_heq (B := G.Hom a c) rfl rfl rfl (heq_of_eq hzf) (heq_of_eq hsf)
              (map₂_left_heq (D.grayCategory_zorro f) rfl (D.triangulatorIso_hom_heq tri f) g)
              HEq.rfl)))
  untwist := fun {a b : G.Obj} (f : G.Hom a b) => by
    have hz := (G.map_right (D.sharp f)
      (G.grayCategory.zorro D.pivotal D.sharp D.fold D.sharp_sharp f :
        G.obj f (G.id b) ⟶ G.obj (G.id a) f)).trans
          (congrArg (G.lmap (D.sharp f)) (D.grayCategory_zorro f))
    have hs := G.map_right (D.sharp f) (straight f)
    have hz' := (G.map_left ((D.pivotal b a).dual (G.grayCategory.zorro D.pivotal D.sharp D.fold
      D.sharp_sharp (D.sharp f) : G.obj (D.sharp f) (G.id a) ⟶ G.obj (G.id b) (D.sharp f))) f).trans
        (congrArg (fun X => G.rmap ((D.pivotal b a).dual X) f) (D.grayCategory_zorro (D.sharp f)))
    have hs' := G.map_left ((D.pivotal b a).dual (straight (D.sharp f))) f
    have hD := congrArg (eqToHom (by simp only [G.obj_assoc] :
        G.obj (G.obj (D.sharp f) f) (G.obj (D.sharp f) f) =
          G.obj (D.sharp f) (G.obj (G.obj f (D.sharp f)) f)) ≫ · ≫
        eqToHom (congrArg (G.obj (D.sharp f)) (G.id_obj f)))
      ((G.map_right (D.sharp f) ((G.comp a a b).map (D.ev f ×ₘ 𝟙 f))).trans
        (congrArg (G.lmap (D.sharp f)) (G.map_left (D.ev f) f)))
    have hr := congrArg₂ (· ≫ ·) (G.map_left (D.fold f) (G.id b))
      (G.map_right (G.obj (D.sharp f) f) (D.fold f))
    have hl := congrArg₂ (· ≫ ·) (G.map_right (G.id b) (D.fold f))
      (G.map_left (D.fold f) (G.obj (D.sharp f) f))
    let w₁ := fun (A : G.obj (D.sharp f) (G.obj f (G.id b)) ⟶
        G.obj (D.sharp f) (G.obj (G.id a) f)) =>
      D.fold f ≫ eqToHom (congrArg (G.obj (D.sharp f)) (G.obj_id f).symm) ≫ A ≫
        eqToHom (congrArg (G.obj (D.sharp f)) (G.id_obj f))
    let w₂ := fun (A : G.obj (G.obj (G.id b) (D.sharp f)) f ⟶
        G.obj (G.obj (D.sharp f) (G.id a)) f) =>
      D.fold f ≫ eqToHom (congrArg (G.obj · f) (G.id_obj (D.sharp f)).symm) ≫ A ≫
        eqToHom (congrArg (G.obj · f) (G.obj_id (D.sharp f)))
    let v₁ := fun (A : G.obj (D.sharp f) (G.obj f (G.id b)) ⟶
        G.obj (D.sharp f) (G.obj (G.id a) f)) =>
      A ≫ eqToHom (congrArg (G.obj (D.sharp f)) (G.id_obj f))
    let v₂ := fun (A : G.obj (G.obj (G.id b) (D.sharp f)) f ⟶
        G.obj (G.obj (D.sharp f) (G.id a)) f) =>
      A ≫ eqToHom (congrArg (G.obj · f) (G.obj_id (D.sharp f)))
    refine exists_loop_cells_heq (B := G.Hom b b) (congrArg w₁ hs) (congrArg w₁ hz)
      (congrArg₂ (fun A C => eqToHom (G.id_obj (G.id b)).symm ≫ A ≫ C) hr hD)
      (congrArg₂ (fun A C => eqToHom (G.id_obj (G.id b)).symm ≫ A ≫ C) hl hD)
      (congrArg w₂ hz') (congrArg w₂ hs') ?_ ?_ ?_ (untwist f)
    · exact whiskerLeft_heq (B := G.Hom b b) rfl rfl rfl HEq.rfl
        (heq_of_eq (congrArg (fun A => eqToHom _ ≫ v₁ A) hs))
        (heq_of_eq (congrArg (fun A => eqToHom _ ≫ v₁ A) hz))
        (whiskerLeft_heq (B := G.Hom b b) rfl rfl rfl HEq.rfl
          (heq_of_eq (congrArg v₁ hs)) (heq_of_eq (congrArg v₁ hz))
          (whiskerRight_heq (B := G.Hom b b) rfl rfl rfl (heq_of_eq hs) (heq_of_eq hz)
            (map₂_right_heq (D.sharp f) rfl (D.grayCategory_zorro f)
              (D.triangulatorIso_inv_heq tri f)) HEq.rfl))
    · exact whiskerLeft_heq (B := G.Hom b b) rfl rfl rfl HEq.rfl
        (heq_of_eq (congrArg₂ (· ≫ ·) hr hD)) (heq_of_eq (congrArg₂ (· ≫ ·) hl hD))
        (whiskerRight_heq (B := G.Hom b b) rfl rfl rfl (heq_of_eq hr) (heq_of_eq hl)
          (tensorator_hom_heq (D.fold f) (D.fold f)) (heq_of_eq hD))
    · exact whiskerLeft_heq (B := G.Hom b b) rfl rfl rfl HEq.rfl
        (heq_of_eq (congrArg (fun A => eqToHom _ ≫ v₂ A) hz'))
        (heq_of_eq (congrArg (fun A => eqToHom _ ≫ v₂ A) hs'))
        (whiskerLeft_heq (B := G.Hom b b) rfl rfl rfl HEq.rfl
          (heq_of_eq (congrArg v₂ hz')) (heq_of_eq (congrArg v₂ hs'))
          (whiskerRight_heq (B := G.Hom b b) rfl rfl rfl (heq_of_eq hz') (heq_of_eq hs')
            (map₂_left_heq (congrArg (D.pivotal b a).dual (D.grayCategory_zorro (D.sharp f))) rfl
              (D.mate_heq rfl (D.grayCategory_zorro (D.sharp f))
                (D.triangulatorIso_inv_heq tri (D.sharp f))) f) HEq.rfl))

end DefectTQFT.GrayData.FoldData
