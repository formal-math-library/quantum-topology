/-
Exchanged tetrahedra tensored with an object.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Square

/-!
# Exchanged tetrahedra tensored with an object

A first factor of a first factor is a first factor, so the exchange of a tetrahedron, tensored on
the right with an object, is a bent mate on first factors with this object added.

## Main results

* `DouglasReutter.Reorder.bendSquare_padded`, `coBendSquare_padded`: the bent mates.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Every 2-morphism is equal to one between equal 1-morphisms. -/
theorem exists_cell_heq {x y x' y' : B} (hx : x = x') (hy : y = y') {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} (hf : HEq f f') (hg : HEq g g') (α : f' ⟶ g') :
    ∃ β : f ⟶ g, HEq β α := by
  subst hx hy
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact ⟨α, HEq.rfl⟩

/-- Isomorphisms with equal 2-morphisms are equal. -/
theorem iso_heq_of_hom_heq {x y x' y' : B} (hx : x = x') (hy : y = y') {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} (hf : HEq f f') (hg : HEq g g') {φ : f ≅ g} {ψ : f' ≅ g'}
    (h : HEq φ.hom ψ.hom) : HEq φ ψ := by
  subst hx hy
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact heq_of_eq (Iso.ext (eq_of_heq h))

variable [Bicategory.Strict B] {M : SemistrictMonoidal B} {P : M.PlanarPivotal} (S : Pivotal P)
  {a : B}

omit S in
/-- A first factor of a first factor. -/
theorem frontFace_frontFace_heq {A b e : B} (t : M.tensorObj A b ⟶ e) (C D : B) :
    HEq (frontFace (frontFace t C) D) (frontFace t (M.tensorObj C D)) :=
  (((frontFace_heq _ D).trans (M.tensorRight_obj_congr rfl (M.tensorObj_assoc A b C).symm rfl
    (frontFace_heq t C))).trans (M.tensorRight_tensorRight_obj C D t)).trans
      (frontFace_heq t _).symm

/-- Exchanges of equal 1-morphisms. -/
theorem swapTri_heq {X X' Y Y' : B} (hX : X = X') (hY : Y = Y') {t : M.tensorObj a X ⟶ Y}
    {t' : M.tensorObj a X' ⟶ Y'} (ht : HEq t t') : HEq (swapTri S t) (swapTri S t') := by
  subst hX hY
  rw [eq_of_heq ht]

/-- The isomorphism of a first factor of a first factor. -/
theorem frontFaceIso_frontFaceIso_heq {b e : B} {t : M.tensorObj a b ⟶ e}
    {g : M.tensorObj (S.dualObj a) e ⟶ b} (ν : SwapIso S t g) (C D : B) :
    HEq (frontFaceIso S (frontFaceIso S ν C) D) (frontFaceIso S ν (M.tensorObj C D)) := by
  have hb := M.tensorObj_assoc b C D
  have he := M.tensorObj_assoc e C D
  refine iso_heq_of_hom_heq (congrArg (M.tensorObj (S.dualObj a)) he) hb
    (frontFace_frontFace_heq g C D) (swapTri_heq S hb he (frontFace_frontFace_heq t C D)) ?_
  exact (((triIso_frontFace_heq S D (frontFaceIso S ν C)).1.trans
    (M.tensorRight_map_congr rfl (M.tensorObj_assoc _ _ _).symm rfl (frontFace_heq g C)
      (bendTri_frontFace_heq S C t) (triIso_frontFace_heq S C ν).1)).trans
    (M.tensorRight_tensorRight_map C D _)).trans
      (triIso_frontFace_heq S (M.tensorObj C D) ν).1.symm

variable {b c d e f g : B} {t₀₁₂ : M.tensorObj a b ⟶ e}
  {g₀₁₂ : M.tensorObj (S.dualObj a) e ⟶ b} (t₀₂₃ : M.tensorObj e c ⟶ g)
  (t₁₂₃ : M.tensorObj b c ⟶ f) {t₀₁₃ : M.tensorObj a f ⟶ g}
  {g₀₁₃ : M.tensorObj (S.dualObj a) g ⟶ f} (c₀₁₂ : SwapIso S t₀₁₂ g₀₁₂)
  (c₀₁₃ : SwapIso S t₀₁₃ g₀₁₃)

variable (d) in
omit c₀₁₂ c₀₁₃ in
/-- The two sides of a square tensored with an object, on first factors. -/
theorem padded_sides_heq (t₀₁₂ : M.tensorObj a b ⟶ e) (t₀₁₃ : M.tensorObj a f ⟶ g) :
    HEq ((M.tensorLeft a).obj (frontFace t₁₂₃ d) ≫ frontFace t₀₁₃ d)
        ((M.tensorRight d).obj ((M.tensorLeft a).obj t₁₂₃ ≫ t₀₁₃)) ∧
      HEq (frontFace t₀₁₂ (M.tensorObj c d) ≫ frontFace t₀₂₃ d)
        ((M.tensorRight d).obj (frontFace t₀₁₂ c ≫ t₀₂₃)) :=
  ⟨(comp_heq_comp (by simp only [M.tensorObj_assoc]) (M.tensorObj_assoc a f d).symm rfl
      ((M.tensorLeft_obj_congr rfl (M.tensorObj_assoc b c d).symm rfl
        (frontFace_heq t₁₂₃ d)).trans (M.tensorLeft_tensorRight_obj _ _ _))
      (frontFace_heq t₀₁₃ d)).trans (heq_of_eq (M.tensorRight_comp _ _ _).symm),
    (comp_heq_comp (by simp only [M.tensorObj_assoc]) (M.tensorObj_assoc e c d).symm rfl
      ((frontFace_frontFace_heq t₀₁₂ c d).symm.trans (frontFace_heq _ d))
      (frontFace_heq t₀₂₃ d)).trans (heq_of_eq (M.tensorRight_comp _ _ _).symm)⟩

/-- **An exchanged square tensored with an object.** -/
theorem bendSquare_padded (x : (M.tensorLeft a).obj t₁₂₃ ≫ t₀₁₃ ⟶ frontFace t₀₁₂ c ≫ t₀₂₃)
    (x' : (M.tensorLeft a).obj (frontFace t₁₂₃ d) ≫ frontFace t₀₁₃ d ⟶
      frontFace t₀₁₂ (M.tensorObj c d) ≫ frontFace t₀₂₃ d)
    (hx : HEq x' ((M.tensorRight d).map x)) :
    HEq (bendSquare S (frontFaceIso S c₀₁₂ (M.tensorObj c d)) (frontFaceIso S c₀₁₃ d)
        (frontFace t₁₂₃ d) (frontFace t₀₂₃ d) x')
      ((M.tensorRight d).map
        (bendSquare S (frontFaceIso S c₀₁₂ c) c₀₁₃ t₁₂₃ t₀₂₃ x)) := by
  have hb := (M.tensorObj_assoc b c d).symm
  have he := (M.tensorObj_assoc e c d).symm
  obtain ⟨x₁, hx₁⟩ := exists_cell_heq (B := B) (by simp only [M.tensorObj_assoc]) rfl
    ((comp_heq_comp (congrArg (M.tensorObj a) hb.symm) rfl rfl
      (M.tensorLeft_obj_congr rfl hb.symm rfl (frontFace_heq t₁₂₃ d).symm) HEq.rfl).trans
        (padded_sides_heq d t₀₂₃ t₁₂₃ t₀₁₂ t₀₁₃).1)
    ((comp_heq_comp (congrArg (M.tensorObj a) hb.symm) he.symm rfl
      (frontFace_frontFace_heq t₀₁₂ c d) (frontFace_heq t₀₂₃ d).symm).trans
        (padded_sides_heq d t₀₂₃ t₁₂₃ t₀₁₂ t₀₁₃).2)
    ((M.tensorRight d).map x)
  exact (bendSquare_congr S hb rfl he rfl (frontFace_frontFace_heq t₀₁₂ c d).symm HEq.rfl
    (frontFace_frontFace_heq g₀₁₂ c d).symm HEq.rfl
    (frontFaceIso_frontFaceIso_heq S c₀₁₂ c d).symm HEq.rfl (frontFace_heq t₁₂₃ d)
    (frontFace_heq t₀₂₃ d) (hx.trans hx₁.symm)).trans
      (bendSquare_tensorRight S d (frontFaceIso S c₀₁₂ c) c₀₁₃ t₁₂₃ t₀₂₃ x x₁ hx₁)

/-- **An exchanged square tensored with an object**, in the opposite direction. -/
theorem coBendSquare_padded (y : frontFace t₀₁₂ c ≫ t₀₂₃ ⟶ (M.tensorLeft a).obj t₁₂₃ ≫ t₀₁₃)
    (y' : frontFace t₀₁₂ (M.tensorObj c d) ≫ frontFace t₀₂₃ d ⟶
      (M.tensorLeft a).obj (frontFace t₁₂₃ d) ≫ frontFace t₀₁₃ d)
    (hy : HEq y' ((M.tensorRight d).map y)) :
    HEq (coBendSquare S (frontFaceIso S c₀₁₂ (M.tensorObj c d)) (frontFaceIso S c₀₁₃ d)
        (frontFace t₁₂₃ d) (frontFace t₀₂₃ d) y')
      ((M.tensorRight d).map
        (coBendSquare S (frontFaceIso S c₀₁₂ c) c₀₁₃ t₁₂₃ t₀₂₃ y)) := by
  have hb := (M.tensorObj_assoc b c d).symm
  have he := (M.tensorObj_assoc e c d).symm
  obtain ⟨y₁, hy₁⟩ := exists_cell_heq (B := B) (by simp only [M.tensorObj_assoc]) rfl
    ((comp_heq_comp (congrArg (M.tensorObj a) hb.symm) he.symm rfl
      (frontFace_frontFace_heq t₀₁₂ c d) (frontFace_heq t₀₂₃ d).symm).trans
        (padded_sides_heq d t₀₂₃ t₁₂₃ t₀₁₂ t₀₁₃).2)
    ((comp_heq_comp (congrArg (M.tensorObj a) hb.symm) rfl rfl
      (M.tensorLeft_obj_congr rfl hb.symm rfl (frontFace_heq t₁₂₃ d).symm) HEq.rfl).trans
        (padded_sides_heq d t₀₂₃ t₁₂₃ t₀₁₂ t₀₁₃).1)
    ((M.tensorRight d).map y)
  exact (coBendSquare_congr S hb rfl he rfl (frontFace_frontFace_heq t₀₁₂ c d).symm HEq.rfl
    (frontFace_frontFace_heq g₀₁₂ c d).symm HEq.rfl
    (frontFaceIso_frontFaceIso_heq S c₀₁₂ c d).symm HEq.rfl (frontFace_heq t₁₂₃ d)
    (frontFace_heq t₀₂₃ d) (hy.trans hy₁.symm)).trans
      (coBendSquare_tensorRight S d (frontFaceIso S c₀₁₂ c) c₀₁₃ t₁₂₃ t₀₂₃ y y₁ hy₁)

end DouglasReutter.Reorder
