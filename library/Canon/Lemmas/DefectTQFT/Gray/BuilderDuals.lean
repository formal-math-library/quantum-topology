import Canon.Lemmas.DefectTQFT.Gray.BuilderFolds

/-!
# The triangulator of a product and the untwisting of a fold

Over `DefectTQFT.GrayData` with folds, a family of triangulators determines the two composites
which occur in the axioms of a Gray category with duals: the triangulator of the factors of a
product after exchanging the inner folds, and the loop which untwists a fold.

## Main definitions

* `DefectTQFT.GrayData.FoldData.compTriangulator`: the triangulator built from those of factors.
* `DefectTQFT.GrayData.FoldData.twistLoop`: the loop at a fold.

## Main results

* `DefectTQFT.GrayData.FoldData.zorro_exchange`, `DefectTQFT.GrayData.FoldData.fold_exchange`.
-/

universe w v u u₀

open CategoryTheory Bicategory

namespace DefectTQFT.GrayData.FoldData

open Pasting

variable {G : GrayData.{w, v, u, u₀}} (D : G.FoldData) {a b c : G.Obj}

/-- After the exchange of the inner folds, the Z of a product is the Z of the second factor,
followed by the Z of the first. -/
theorem zorro_exchange (f : G.Hom a b) (g : G.Hom b c) :
    eqToHom (G.obj_assoc f g (G.id c)) ≫ G.lmap f (G.lmap g (D.fold g)) ≫
      eqToHom (by rw [G.obj_assoc, G.obj_assoc, G.id_obj]) ≫
      G.rmap (G.lmap f (D.ev g)) (G.obj (G.id b) g) ≫
      G.lmap (G.obj f (G.id b)) (G.rmap (D.fold f) g) ≫
      eqToHom (by rw [G.obj_id, G.obj_assoc, G.obj_assoc]) ≫
      G.rmap (D.ev f) (G.obj f g) =
    eqToHom (G.obj_assoc f g (G.id c)) ≫ G.lmap f (D.zorro g) ≫
      eqToHom (G.obj_assoc f (G.id b) g).symm ≫ G.rmap (D.zorro f) g ≫
        eqToHom (G.obj_assoc (G.id a) f g) := by
  have h₁ : G.rmap (G.lmap f (D.ev g)) (G.obj (G.id b) g) =
      eqToHom (by simp only [G.obj_assoc, G.id_obj]) ≫ G.lmap f (G.rmap (D.ev g) g) ≫
        eqToHom (by simp only [G.obj_assoc, G.id_obj]) :=
    (conj_eqToHom_iff_heq _ _ (by simp only [G.obj_assoc, G.id_obj])
      (by simp only [G.obj_assoc, G.id_obj])).2
      ((rmap_heq rfl rfl HEq.rfl (G.id_obj g)).trans (G.rmap_lmap ..))
  have h₂ : G.rmap (G.lmap f (D.fold f)) g =
      eqToHom (G.obj_assoc f (G.id b) g) ≫ G.lmap f (G.rmap (D.fold f) g) ≫
        eqToHom (G.obj_assoc f _ g).symm :=
    (conj_eqToHom_iff_heq _ _ (G.obj_assoc ..) (G.obj_assoc ..)).2 (G.rmap_lmap ..)
  have h₃ : G.rmap (G.rmap (D.ev f) f) g =
      eqToHom (G.obj_assoc ..) ≫ G.rmap (D.ev f) (G.obj f g) ≫
        eqToHom (G.obj_assoc ..).symm :=
    (conj_eqToHom_iff_heq _ _ (G.obj_assoc ..) (G.obj_assoc ..)).2 (G.rmap_rmap ..)
  have h₄ : G.lmap (G.obj f (G.id b)) (G.rmap (D.fold f) g) =
      eqToHom (by rw [G.obj_id]) ≫ G.lmap f (G.rmap (D.fold f) g) ≫
        eqToHom (by rw [G.obj_id]) :=
    (conj_eqToHom_iff_heq _ _ (by rw [G.obj_id]) (by rw [G.obj_id])).2
      (lmap_heq (G.obj_id f) rfl rfl HEq.rfl)
  simp [zorro, G.lmap_comp, G.rmap_comp, lmap_eqToHom, rmap_eqToHom, h₁, h₂, h₃, h₄]

variable (tri : ∀ {a b : G.Obj} (f : G.Hom a b), D.zorro f ≅ straight f)

/-- The triangulator of a product built from the exchange of the inner folds and the
triangulators of the two factors. -/
def compTriangulator (f : G.Hom a b) (g : G.Hom b c) :
    D.zorro (G.obj f g) ⟶ straight (G.obj f g) :=
  eqToHom ((D.zorro_obj f g).trans (by simp)) ≫
    (eqToHom (G.obj_assoc f g (G.id c)) ≫ G.lmap f (G.lmap g (D.fold g)) ≫
        eqToHom (by rw [G.obj_assoc, G.obj_assoc, G.id_obj])) ◁
      (G.tens (G.lmap f (D.ev g)) (G.rmap (D.fold f) g)).inv ▷
      (eqToHom (by rw [G.obj_id, G.obj_assoc, G.obj_assoc]) ≫
        G.rmap (D.ev f) (G.obj f g)) ≫
    eqToHom (by simpa using D.zorro_exchange f g) ≫
    eqToHom (G.obj_assoc f g (G.id c)) ◁ G.lmap₂ f (tri g).hom ▷
      (eqToHom (G.obj_assoc f (G.id b) g).symm ≫ G.rmap (D.zorro f) g ≫
        eqToHom (G.obj_assoc (G.id a) f g)) ≫
    eqToHom (G.obj_assoc f g (G.id c)) ◁ G.lmap f (straight g) ◁
      eqToHom (G.obj_assoc f (G.id b) g).symm ◁
        G.rmap₂ (tri f).hom g ▷ eqToHom (G.obj_assoc (G.id a) f g) ≫
    eqToHom (by simp [straight, lmap_eqToHom, rmap_eqToHom])

/-- The dual of the Z of a reversed 1-morphism is the fold followed by the opposite fold. -/
theorem dual_zorro_sharp (f : G.Hom a b) :
    (D.pivotal b a).dual (D.zorro (D.sharp f)) =
      G.rmap (D.fold f) (D.sharp f) ≫ eqToHom (G.obj_assoc (D.sharp f) f (D.sharp f)) ≫
        G.lmap (D.sharp f) (D.ev f) := by
  have h₁ : (D.pivotal b b).dual (D.ev (D.sharp f)) = D.fold f ≫
      eqToHom (congrArg (G.obj (D.sharp f)) (D.sharp_sharp f).symm) := by
    rw [ev, (D.pivotal b b).dual_comp, D.dual_eqToHom, (D.pivotal b b).dual_dual]
    exact eq_of_heq ((comp_eqToHom_heq _ _).trans
      ((D.fold_heq (D.sharp_sharp f)).trans (comp_eqToHom_heq _ _).symm))
  have h₂ : (D.pivotal a a).dual (D.fold (D.sharp f)) =
      eqToHom (congrArg (G.obj · (D.sharp f)) (D.sharp_sharp f)) ≫ D.ev f := by
    simp [ev]
  rw [zorro, (D.pivotal b a).dual_comp, (D.pivotal b a).dual_comp, D.dual_eqToHom,
    ← D.rmap_dual, ← D.lmap_dual, h₁, h₂]
  simp [G.rmap_comp, G.lmap_comp, lmap_eqToHom, rmap_eqToHom]

/-- The two folds at the middle of a fold with a Z in one branch, exchanged: a fold with the
dual Z in the other branch. -/
theorem fold_exchange (f : G.Hom a b) :
    eqToHom (G.id_obj (G.id b)).symm ≫ G.lmap (G.id b) (D.fold f) ≫
      G.rmap (D.fold f) (G.obj (D.sharp f) f) ≫
      eqToHom (by simp only [G.obj_assoc]) ≫
      G.lmap (D.sharp f) (G.rmap (D.ev f) f) ≫ eqToHom (by rw [G.id_obj]) =
    D.fold f ≫ eqToHom (congrArg (G.obj · f) (G.id_obj (D.sharp f)).symm) ≫
      G.rmap ((D.pivotal b a).dual (D.zorro (D.sharp f))) f ≫
        eqToHom (congrArg (G.obj · f) (G.obj_id (D.sharp f))) := by
  have h₁ : G.rmap (G.rmap (D.fold f) (D.sharp f)) f =
      eqToHom (G.obj_assoc ..) ≫ G.rmap (D.fold f) (G.obj (D.sharp f) f) ≫
        eqToHom (G.obj_assoc ..).symm :=
    (conj_eqToHom_iff_heq _ _ (G.obj_assoc ..) (G.obj_assoc ..)).2 (G.rmap_rmap ..)
  have h₂ : G.rmap (G.lmap (D.sharp f) (D.ev f)) f =
      eqToHom (G.obj_assoc ..) ≫ G.lmap (D.sharp f) (G.rmap (D.ev f) f) ≫
        eqToHom (G.obj_assoc ..).symm :=
    (conj_eqToHom_iff_heq _ _ (G.obj_assoc ..) (G.obj_assoc ..)).2 (G.rmap_lmap ..)
  have h₃ : G.lmap (G.id b) (D.fold f) =
      eqToHom (G.id_obj _) ≫ D.fold f ≫ eqToHom (G.id_obj _).symm :=
    (conj_eqToHom_iff_heq _ _ (G.id_obj _) (G.id_obj _)).2 (G.lmap_id_obj _)
  simp [D.dual_zorro_sharp, G.rmap_comp, rmap_eqToHom, h₁, h₂, h₃]

/-- A fold with straight 2-morphisms in its first branch is the fold. -/
theorem fold_straight (f : G.Hom a b) :
    D.fold f ≫ eqToHom (congrArg (G.obj (D.sharp f)) (G.obj_id f).symm) ≫
      G.lmap (D.sharp f) (straight f) ≫ eqToHom (congrArg (G.obj (D.sharp f)) (G.id_obj f)) =
    D.fold f := by
  simp [straight, lmap_eqToHom]

/-- A fold with the dual straight 2-morphism in its second branch is the fold. -/
theorem fold_dual_straight (f : G.Hom a b) :
    D.fold f ≫ eqToHom (congrArg (G.obj · f) (G.id_obj (D.sharp f)).symm) ≫
      G.rmap ((D.pivotal b a).dual (straight (D.sharp f))) f ≫
        eqToHom (congrArg (G.obj · f) (G.obj_id (D.sharp f))) = D.fold f := by
  simp [straight, rmap_eqToHom, D.dual_eqToHom]

/-- A fold with a Z in its first branch is two folds, the outer one first. -/
theorem fold_zorro (f : G.Hom a b) :
    D.fold f ≫ eqToHom (congrArg (G.obj (D.sharp f)) (G.obj_id f).symm) ≫
      G.lmap (D.sharp f) (D.zorro f) ≫ eqToHom (congrArg (G.obj (D.sharp f)) (G.id_obj f)) =
    eqToHom (G.id_obj (G.id b)).symm ≫
      (G.rmap (D.fold f) (G.id b) ≫ G.lmap (G.obj (D.sharp f) f) (D.fold f)) ≫
        eqToHom (by simp only [G.obj_assoc]) ≫ G.lmap (D.sharp f) (G.rmap (D.ev f) f) ≫
          eqToHom (congrArg (G.obj (D.sharp f)) (G.id_obj f)) := by
  have h₁ : G.rmap (D.fold f) (G.id b) =
      eqToHom (G.obj_id _) ≫ D.fold f ≫ eqToHom (G.obj_id _).symm :=
    (conj_eqToHom_iff_heq _ _ (G.obj_id _) (G.obj_id _)).2 (G.rmap_obj_id _)
  have h₂ : G.lmap (D.sharp f) (G.lmap f (D.fold f)) =
      eqToHom (G.obj_assoc ..).symm ≫ G.lmap (G.obj (D.sharp f) f) (D.fold f) ≫
        eqToHom (G.obj_assoc ..) :=
    (conj_eqToHom_iff_heq _ _ (G.obj_assoc ..).symm (G.obj_assoc ..).symm).2
      (G.lmap_lmap ..).symm
  simp [zorro, G.lmap_comp, lmap_eqToHom, h₁, h₂]

/-- The loop at a fold: the inverse triangulator in one branch, the exchange of the two folds, and
the dual inverse triangulator of the reversed 1-morphism in the other branch. -/
def twistLoop (f : G.Hom a b) : D.fold f ⟶ D.fold f :=
  eqToHom (D.fold_straight f).symm ≫
    D.fold f ◁ eqToHom (congrArg (G.obj (D.sharp f)) (G.obj_id f).symm) ◁
      G.lmap₂ (D.sharp f) (tri f).inv ▷ eqToHom (congrArg (G.obj (D.sharp f)) (G.id_obj f)) ≫
    eqToHom (D.fold_zorro f) ≫
    eqToHom (G.id_obj (G.id b)).symm ◁ (G.tens (D.fold f) (D.fold f)).hom ▷
      (eqToHom (by simp only [G.obj_assoc]) ≫ G.lmap (D.sharp f) (G.rmap (D.ev f) f) ≫
        eqToHom (congrArg (G.obj (D.sharp f)) (G.id_obj f))) ≫
    eqToHom (by simpa using D.fold_exchange f) ≫
    D.fold f ◁ eqToHom (congrArg (G.obj · f) (G.id_obj (D.sharp f)).symm) ◁
      G.rmap₂ ((D.pivotal b a).toRightDuals.mate (tri (D.sharp f)).inv) f ▷
        eqToHom (congrArg (G.obj · f) (G.obj_id (D.sharp f))) ≫
    eqToHom (D.fold_dual_straight f)

end DefectTQFT.GrayData.FoldData
