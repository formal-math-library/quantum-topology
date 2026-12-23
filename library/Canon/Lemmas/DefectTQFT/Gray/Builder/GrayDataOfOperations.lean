import Canon.Lemmas.DefectTQFT.Gray.Builder.Cells
import Canon.Lemmas.DefectTQFT.Gray.Builder.Category

/-!
# From coherent operations to whiskering data

Coherent Gray operations give `DefectTQFT.GrayData`: a cell whiskered by a 1-morphism is its Gray
product with an identity, and the interchange is the tensorator.

## Main definitions

* `DefectTQFT.GrayOperations.IsCoherent.grayData`: the data.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory

namespace DefectTQFT.GrayOperations.IsCoherent

variable {k : Type uk} [Field k] {O : GrayOperations.{w, v, u, u₀} k False} [hO : Fact O.IsCoherent]
  {a b c : O.Obj}

/-- An identification is equal to the identity 3-morphism of its source. -/
theorem eqToHom_heq_id₃ {f g : O.Hom₁ a b} {X Y : f ⟶ g} (e : X = Y) :
    HEq (eqToHom e : X ⟶ Y) (O.id₃ X) := by
  subst e; rfl

/-- Rewriting the source is composition with an identification. -/
theorem castSource_eq {f g : O.Hom₁ a b} {X X' Y : f ⟶ g} (e : X = X') (φ : X ⟶ Y) :
    O.castSource e φ = eqToHom e.symm ≫ φ := by
  subst e; simp [GrayOperations.castSource]

/-- Composition of 2-cells is the vertical composition of 3-morphisms. -/
theorem comp₃_eq {f g : O.Hom₁ a b} {X Y W : f ⟶ g} (φ : X ⟶ Y) (ψ : Y ⟶ W) :
    φ ≫ ψ = O.comp₃ φ ψ := rfl

/-- The tensorator as an isomorphism. -/
noncomputable def tensoratorIso {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : f ⟶ f') (Y : g ⟶ g') :
    @Iso (O.comp₁ f g ⟶ O.comp₁ f' g') _
      (O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ (O.id₂ f') Y))
      (O.comp₂ (O.box₂ (O.id₂ f) Y) (O.box₂ X (O.id₂ g'))) where
  hom := O.tensorator X Y
  inv := (hO.out.tensorator_invertible X Y).choose
  hom_inv_id := (hO.out.tensorator_invertible X Y).choose_spec.1
  inv_hom_id := (hO.out.tensorator_invertible X Y).choose_spec.2

variable (O) in
/-- The whiskering data of coherent operations. -/
noncomputable def grayData : GrayData.{w, v, u, u₀} where
  Obj := O.Obj
  Hom := O.Hom₁
  id := O.id₁
  obj f g := O.comp₁ f g
  rmap X g := O.box₂ X (O.id₂ g)
  lmap f _ _ Y := O.box₂ (O.id₂ f) Y
  rmap₂ η g := O.box₃ η (O.id₃ (O.id₂ g))
  lmap₂ f _ _ _ _ θ := O.box₃ (O.id₃ (O.id₂ f)) θ
  rmap_id f g := hO.out.box₂_id f g
  lmap_id f g := hO.out.box₂_id f g
  rmap_comp X X' g := hO.out.box₂_comp_id X X' g
  lmap_comp f _ _ _ Y Y' := hO.out.box₂_id_comp f Y Y'
  rmap₂_id X g := hO.out.box₃_id_id X (O.id₂ g)
  lmap₂_id f _ _ Y := hO.out.box₃_id_id (O.id₂ f) Y
  rmap₂_comp η η' g := by
    refine Eq.trans ?_ (hO.out.box₃_comp η η' (O.id₃ (O.id₂ g)) (O.id₃ (O.id₂ g)))
    rw [hO.out.id_comp₃]
    rfl
  lmap₂_comp f _ _ _ _ _ θ θ' := by
    refine Eq.trans ?_ (hO.out.box₃_comp (O.id₃ (O.id₂ f)) (O.id₃ (O.id₂ f)) θ θ')
    rw [hO.out.id_comp₃]
    rfl
  rmap₂_whiskerLeft := fun {_ _ _ _ _ _} X {_ _} η g => by
    refine eq_conj_of_heq (hO.out.box₂_comp_id ..) (hO.out.box₂_comp_id ..) ?_
    rw [whiskerLeft_eq, whiskerLeft_eq, ← hO.out.box₃_id_id]
    exact hO.out.box₃_hcomp_id _ η g
  rmap₂_whiskerRight := fun {_ _ _ _ _ _ _ _} η Z g => by
    refine eq_conj_of_heq (hO.out.box₂_comp_id ..) (hO.out.box₂_comp_id ..) ?_
    rw [whiskerRight_eq, whiskerRight_eq, ← hO.out.box₃_id_id]
    exact hO.out.box₃_hcomp_id η _ g
  lmap₂_whiskerLeft := fun {_ _ _} f {_ _ _} Y {_ _} θ => by
    refine eq_conj_of_heq (hO.out.box₂_id_comp ..) (hO.out.box₂_id_comp ..) ?_
    rw [whiskerLeft_eq, whiskerLeft_eq, ← hO.out.box₃_id_id]
    exact hO.out.box₃_id_hcomp f _ θ
  lmap₂_whiskerRight := fun {_ _ _} f {_ _ _ _ _} θ Z => by
    refine eq_conj_of_heq (hO.out.box₂_id_comp ..) (hO.out.box₂_id_comp ..) ?_
    rw [whiskerRight_eq, whiskerRight_eq, ← hO.out.box₃_id_id]
    exact hO.out.box₃_id_hcomp f θ _
  tens X Y := tensoratorIso X Y
  tens_natural_left := fun {_ _ _ _ _ _ _ X X'} η Y => by
    have h := hO.out.tensorator_natural η (O.id₃ Y)
    rw [hO.out.box₃_id_id, hO.out.box₃_id_id] at h
    exact h
  tens_natural_right := fun {_ _ _ _ _ _ _} X {Y Y'} θ => by
    have h := hO.out.tensorator_natural (O.id₃ X) θ
    rw [hO.out.box₃_id_id, hO.out.box₃_id_id] at h
    exact h
  tens_id_left f _ _ Y := by
    refine eq_of_heq ((hO.out.tensorator_id_left f Y).trans ?_)
    refine HEq.trans ?_ (eqToHom_heq_id₃ _).symm
    refine congr_arg_heq (fun W => O.id₃ W) ?_
    show _ = O.comp₂ (O.box₂ (O.id₂ f) (O.id₂ _)) _
    rw [hO.out.box₂_id, hO.out.id_comp₂]
  tens_id_right X g := by
    refine eq_of_heq ((hO.out.tensorator_id_right X g).trans ?_)
    refine HEq.trans ?_ (eqToHom_heq_id₃ _).symm
    refine congr_arg_heq (fun W => O.id₃ W) ?_
    show _ = O.comp₂ _ (O.box₂ (O.id₂ _) (O.id₂ g))
    rw [hO.out.box₂_id, hO.out.comp₂_id]
  tens_comp_left := fun {_ _ _ _ _ _ _ _} X X' Y => by
    refine (eq_conj_of_heq ?_ ?_ (hO.out.tensorator_comp_left X X' Y)).trans ?_
    · rw [hO.out.box₂_comp_id, hO.out.comp₂_assoc]
    · rw [hO.out.box₂_comp_id, hO.out.comp₂_assoc]
    · erw [castSource_eq, ← comp₃_eq]
      simp [whiskerLeft_eq, whiskerRight_eq, tensoratorIso]
  tens_comp_right := fun {_ _ _ _ _ _ _ _} X Y Y' => by
    refine (eq_conj_of_heq ?_ ?_ (hO.out.tensorator_comp_right X Y Y')).trans ?_
    · rw [hO.out.box₂_id_comp, hO.out.comp₂_assoc]
    · rw [hO.out.box₂_id_comp, hO.out.comp₂_assoc]
    · erw [castSource_eq, ← comp₃_eq]
      simp [whiskerLeft_eq, whiskerRight_eq, tensoratorIso]
  obj_assoc := hO.out.comp₁_assoc
  rmap_rmap X g h := by
    refine (hO.out.box₂_assoc X (O.id₂ g) (O.id₂ h)).trans ?_
    rw [hO.out.box₂_id]
  rmap_lmap f _ _ Y h := hO.out.box₂_assoc (O.id₂ f) Y (O.id₂ h)
  lmap_lmap f g _ _ Z := by
    refine HEq.trans ?_ (hO.out.box₂_assoc (O.id₂ f) (O.id₂ g) Z)
    rw [hO.out.box₂_id]
  rmap₂_rmap₂ η g h := by
    refine (hO.out.box₃_assoc η (O.id₃ (O.id₂ g)) (O.id₃ (O.id₂ h))).trans ?_
    rw [hO.out.box₃_id_id, hO.out.box₂_id]
  rmap₂_lmap₂ f _ _ _ _ θ h := hO.out.box₃_assoc (O.id₃ (O.id₂ f)) θ (O.id₃ (O.id₂ h))
  lmap₂_lmap₂ f g _ _ _ _ θ := by
    refine HEq.trans ?_ (hO.out.box₃_assoc (O.id₃ (O.id₂ f)) (O.id₃ (O.id₂ g)) θ)
    rw [hO.out.box₃_id_id, hO.out.box₂_id]
  tens_rmap_left X g _ _ Z := hO.out.tensorator_box_left X g Z
  tens_lmap_left f _ _ Y _ _ Z := hO.out.tensorator_box_middle f Y Z
  tens_rmap_right X _ _ Y h := hO.out.tensorator_box_right X Y h
  id_obj := hO.out.id_comp₁
  obj_id := hO.out.comp₁_id
  lmap_id_obj := hO.out.id_box₂
  rmap_obj_id := hO.out.box₂_id₁
  lmap₂_id_obj := hO.out.id_box₃
  rmap₂_obj_id := hO.out.box₃_id₁

end DefectTQFT.GrayOperations.IsCoherent
