/-
Mates of squares tensored with an object, and mates of interchangers.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Mate
import Canon.Lemmas.Bicategory.Semistrict.PlanarTrace

/-!
# Mates and the tensor product

Tensoring a square with an object commutes with taking mates, as it carries chosen units and
counits to chosen ones.  The interchanger of `t` with a second 1-morphism is a square whose mates
are the interchanger of the adjoint of `t` with it and the inverse of this, by naturality in the
first argument at the chosen units.

## Main results

* `DouglasReutter.Reorder.mate_tensorRight`, `comate_tensorRight`: mates of tensored squares.
* `DouglasReutter.Reorder.mate_interchange`, `comate_interchange`: mates of interchangers.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

/-- An adjunction with the left adjoint replaced by an equal 1-morphism. -/
def congrLeft {f f' : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) (h : f = f') : f' ⊣ g where
  unit := adj.unit ≫ eqToHom (congrArg (· ≫ g) h)
  counit := eqToHom (congrArg (g ≫ ·) h).symm ≫ adj.counit
  left_triangle := by subst h; simp
  right_triangle := by subst h; simp

section Congr

variable {l₁ : a ⟶ b} {r₁ r₁' : b ⟶ a} {l₂ : c ⟶ d} {r₂ r₂' : d ⟶ c} {g : a ⟶ c} {k : b ⟶ d}

/-- Mates for adjunctions with equal right adjoints. -/
theorem mateEquiv_congrRight (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (h₁ : r₁ = r₁') (h₂ : r₂ = r₂')
    (α : g ≫ l₂ ⟶ l₁ ≫ k) :
    mateEquiv (congrRight adj₁ h₁) (congrRight adj₂ h₂) α =
      eqToHom (congrArg (· ≫ g) h₁).symm ≫ mateEquiv adj₁ adj₂ α ≫
        eqToHom (congrArg (k ≫ ·) h₂) := by
  subst h₁ h₂
  simp [congrRight]

/-- Mates for adjunctions with equal left adjoints. -/
theorem mateEquiv_congrLeft {m₁ m₁' : b ⟶ a} {m₂ m₂' : d ⟶ c} (adj₁ : m₁ ⊣ l₁) (adj₂ : m₂ ⊣ l₂)
    (h₁ : m₁ = m₁') (h₂ : m₂ = m₂') (α : k ≫ m₂' ⟶ m₁' ≫ g) :
    mateEquiv (congrLeft adj₁ h₁) (congrLeft adj₂ h₂) α =
      mateEquiv adj₁ adj₂ (eqToHom (congrArg (k ≫ ·) h₂) ≫ α ≫
        eqToHom (congrArg (· ≫ g) h₁).symm) := by
  subst h₁ h₂
  simp [congrLeft]

end Congr

section Unit

variable {t : a ⟶ b} {p : b ⟶ d} {z : a ⟶ c} {u : c ⟶ d}

/-- The mate in the opposite direction of the inverse of a square that carries the units of
`t* ⊣ t` and of `u* ⊣ u` to one another. -/
theorem comate_eq_of_unit (P : Bicategory.PlanarPivotal B) (χ : z ≫ u ≅ t ≫ p)
    (X : p ≫ P.dual u ⟶ P.dual t ≫ z)
    (h : 𝟙 p ⊗≫ p ◁ (coAdj P u).unit ⊗≫ X ▷ u ⊗≫ P.dual t ◁ χ.hom ⊗≫
        𝟙 ((P.dual t ≫ t) ≫ p) =
      𝟙 p ⊗≫ (coAdj P t).unit ▷ p ⊗≫ 𝟙 ((P.dual t ≫ t) ≫ p)) :
    comate P χ.inv = X := by
  rw [comate, Equiv.symm_apply_eq]
  symm
  simp only [Bicategory.mateEquiv_apply']
  calc
    _ = 𝟙 (t ≫ p) ⊗≫ t ◁ (𝟙 p ⊗≫ p ◁ (coAdj P u).unit ⊗≫ X ▷ u) ⊗≫
        (t ≫ P.dual t) ◁ (χ.hom ≫ χ.inv) ⊗≫ (coAdj P t).counit ▷ (z ≫ u) ⊗≫ 𝟙 _ := by
      rw [χ.hom_inv_id]
      bicategory
    _ = 𝟙 (t ≫ p) ⊗≫ t ◁ (𝟙 p ⊗≫ p ◁ (coAdj P u).unit ⊗≫ X ▷ u ⊗≫ P.dual t ◁ χ.hom ⊗≫
          𝟙 ((P.dual t ≫ t) ≫ p)) ⊗≫
        ((t ≫ P.dual t) ◁ χ.inv ≫ (coAdj P t).counit ▷ (z ≫ u)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 (t ≫ p) ⊗≫ rightZigzag (coAdj P t).unit (coAdj P t).counit ▷ p ⊗≫ χ.inv := by
      rw [h, whisker_exchange, rightZigzag]
      bicategory
    _ = _ := by
      rw [(coAdj P t).right_triangle]
      bicategory

/-- The mate of a square that carries the units of `u` and `t` to one another, followed by that
of the square of units, is the identity. -/
theorem mate_comp_eq_id_of_unit (P : Bicategory.PlanarPivotal B) (χ : z ≫ u ≅ t ≫ p)
    (X : p ≫ P.dual u ⟶ P.dual t ≫ z)
    (h : 𝟙 z ⊗≫ z ◁ (P.adj u).unit ⊗≫ χ.hom ▷ P.dual u ⊗≫ t ◁ X ⊗≫
        𝟙 ((t ≫ P.dual t) ≫ z) =
      𝟙 z ⊗≫ (P.adj t).unit ▷ z ⊗≫ 𝟙 ((t ≫ P.dual t) ≫ z)) :
    mate P χ.hom ≫ X = 𝟙 _ := by
  simp only [mate, Bicategory.mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ P.dual t ◁ (𝟙 z ⊗≫ z ◁ (P.adj u).unit ⊗≫ χ.hom ▷ P.dual u) ⊗≫
        ((P.adj t).counit ▷ (p ≫ P.dual u) ≫ 𝟙 b ◁ X) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P.dual t ◁ (𝟙 z ⊗≫ z ◁ (P.adj u).unit ⊗≫ χ.hom ▷ P.dual u ⊗≫ t ◁ X ⊗≫
          𝟙 ((t ≫ P.dual t) ≫ z)) ⊗≫ (P.adj t).counit ▷ (P.dual t ≫ z) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag (P.adj t).unit (P.adj t).counit ▷ z ⊗≫ 𝟙 _ := by
      rw [h, rightZigzag]
      bicategory
    _ = _ := by
      rw [(P.adj t).right_triangle]
      bicategory

end Unit

variable [Bicategory.Strict B] {M : SemistrictMonoidal B} (P : M.PlanarPivotal)

/-- A square tensored on the right. -/
abbrev tensorRightCell (D : B) {x y y' e : B} {f : x ⟶ y} {g : y ⟶ e} {f' : x ⟶ y'}
    {g' : y' ⟶ e} (α : f ≫ g ⟶ f' ≫ g') :
    (M.tensorRight D).obj f ≫ (M.tensorRight D).obj g ⟶
      (M.tensorRight D).obj f' ≫ (M.tensorRight D).obj g' :=
  eqToHom (M.tensorRight_comp D f g).symm ≫ (M.tensorRight D).map α ≫
    eqToHom (M.tensorRight_comp D f' g')

/-- A square tensored on the left. -/
abbrev tensorLeftCell (D : B) {x y y' e : B} {f : x ⟶ y} {g : y ⟶ e} {f' : x ⟶ y'}
    {g' : y' ⟶ e} (α : f ≫ g ⟶ f' ≫ g') :
    (M.tensorLeft D).obj f ≫ (M.tensorLeft D).obj g ⟶
      (M.tensorLeft D).obj f' ≫ (M.tensorLeft D).obj g' :=
  eqToHom (M.tensorLeft_comp D f g).symm ≫ (M.tensorLeft D).map α ≫
    eqToHom (M.tensorLeft_comp D f' g')

/-- Tensoring on the right commutes with mates for adjunctions whose units and counits it
carries to one another. -/
theorem mateEquiv_tensorRight (D : B) {n : a ⟶ b} {n' : b ⟶ a} {t : c ⟶ d} {t' : d ⟶ c}
    {p : b ⟶ d} {z : a ⟶ c} (adjn : n ⊣ n') (adjt : t ⊣ t')
    (adjn' : (M.tensorRight D).obj n ⊣ (M.tensorRight D).obj n')
    (adjt' : (M.tensorRight D).obj t ⊣ (M.tensorRight D).obj t')
    (hn : adjn'.counit = eqToHom (M.tensorRight_comp D n' n).symm ≫
      (M.tensorRight D).map adjn.counit ≫ eqToHom (M.tensorRight_id D b))
    (ht : adjt'.unit = eqToHom (M.tensorRight_id D c).symm ≫
      (M.tensorRight D).map adjt.unit ≫ eqToHom (M.tensorRight_comp D t t'))
    (α : z ≫ t ⟶ n ≫ p) :
    mateEquiv adjn' adjt' (tensorRightCell D α) = tensorRightCell D (mateEquiv adjn adjt α) := by
  simp only [tensorRightCell, Bicategory.mateEquiv_apply', hn, ht, bicategoricalComp,
    BicategoricalCoherence.iso, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, eqToIso.hom, eqToIso.inv, Functor.map_comp, eqToHom_map,
    M.tensorRight_whiskerLeft, M.tensorRight_whiskerRight, comp_whiskerRight, whiskerLeft_comp,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, id_whiskerRight, Category.assoc,
    Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_trans_assoc]

/-- **Mates of tensored squares.** -/
theorem mate_tensorRight (D : B) {n : a ⟶ b} {p : b ⟶ d} {z : a ⟶ c} {t : c ⟶ d}
    (α : z ≫ t ⟶ n ≫ p) :
    mate P.toPlanarPivotal (tensorRightCell D α) =
      eqToHom (congrArg (· ≫ (M.tensorRight D).obj z) (P.dual_tensorRight D n)) ≫
        tensorRightCell D (mate P.toPlanarPivotal α) ≫
        eqToHom (congrArg ((M.tensorRight D).obj p ≫ ·) (P.dual_tensorRight D t)).symm := by
  have h := mateEquiv_tensorRight (M := M) D (P.adj n) (P.adj t)
    (congrRight (P.adj _) (P.dual_tensorRight D n)) (congrRight (P.adj _) (P.dual_tensorRight D t))
    (P.counit_tensorRight D n) (P.unit_tensorRight D t) α
  rw [mateEquiv_congrRight] at h
  simp only [mate, ← h, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- The counit of `f* ⊣ f` tensored on the right. -/
theorem coAdj_counit_tensorRight (D : B) {X Y : B} (f : X ⟶ Y) :
    eqToHom (congrArg ((M.tensorRight D).obj f ≫ ·) (P.dual_tensorRight D f)).symm ≫
        (coAdj P.toPlanarPivotal ((M.tensorRight D).obj f)).counit =
      eqToHom (M.tensorRight_comp D f (P.dual f)).symm ≫
        (M.tensorRight D).map (coAdj P.toPlanarPivotal f).counit ≫
        eqToHom (M.tensorRight_id D X) := by
  simp only [coAdj, congrRight]
  rw [P.toPlanarPivotal.adj_counit_congr (P.dual_tensorRight D f),
    P.counit_tensorRight']
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]

/-- **Mates of tensored squares in the opposite direction.** -/
theorem comate_tensorRight (D : B) {n : a ⟶ b} {p : b ⟶ d} {z : a ⟶ c} {t : c ⟶ d}
    (β : n ≫ p ⟶ z ≫ t) :
    comate P.toPlanarPivotal (tensorRightCell D β) =
      eqToHom (congrArg ((M.tensorRight D).obj p ≫ ·) (P.dual_tensorRight D t)) ≫
        tensorRightCell D (comate P.toPlanarPivotal β) ≫
        eqToHom (congrArg (· ≫ (M.tensorRight D).obj z) (P.dual_tensorRight D n)).symm := by
  obtain ⟨γ, rfl⟩ :=
    (mateEquiv (coAdj P.toPlanarPivotal n) (coAdj P.toPlanarPivotal t)).surjective β
  have h := mateEquiv_tensorRight (M := M) D (coAdj P.toPlanarPivotal n) (coAdj P.toPlanarPivotal t)
    (congrLeft (coAdj P.toPlanarPivotal ((M.tensorRight D).obj n)) (P.dual_tensorRight D n))
    (congrLeft (coAdj P.toPlanarPivotal ((M.tensorRight D).obj t)) (P.dual_tensorRight D t))
    (coAdj_counit_tensorRight P D n)
    (by simp [congrLeft, coAdj_unit, P.unitL_tensorRight]) γ
  rw [mateEquiv_congrLeft] at h
  simp only [comate, Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  rw [← h]

/-- **The mate of an inverse interchanger** is the interchanger of the adjoint. -/
theorem comate_interchange {A E C C' : B} (t : A ⟶ E) (k : C ⟶ C') :
    comate P.toPlanarPivotal (M.interchange t k).inv =
      eqToHom (congrArg ((M.tensorLeft E).obj k ≫ ·) (P.dual_tensorRight C' t)) ≫
        (M.interchange (P.dual t) k).hom ≫
        eqToHom (congrArg (· ≫ (M.tensorLeft A).obj k) (P.dual_tensorRight C t)).symm := by
  refine comate_eq_of_unit P.toPlanarPivotal _ _ ?_
  rw [coAdj_unit, coAdj_unit, P.unitL_tensorRight, P.unitL_tensorRight]
  have h := M.interchange_naturality_left (P.unitL t) k
  rw [M.interchange_id_left, M.interchange_comp_left] at h
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, whiskerRightIso_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, eqToIso.hom, eqToIso.inv,
    comp_whiskerRight, whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom,
    id_whiskerRight, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    Category.id_comp, Category.comp_id] at h ⊢
  replace h := h.symm
  rw [eqToHom_comp_iff] at h
  rw [h, whiskerLeft_congr (P.dual_tensorRight C t)]
  simp

/-- **The mate of an interchanger** is the inverse interchanger of the adjoint. -/
theorem mate_interchange {A E C C' : B} (t : A ⟶ E) (k : C ⟶ C') :
    mate P.toPlanarPivotal (M.interchange t k).hom =
      eqToHom (congrArg (· ≫ (M.tensorLeft A).obj k) (P.dual_tensorRight C t)) ≫
        (M.interchange (P.dual t) k).inv ≫
        eqToHom (congrArg ((M.tensorLeft E).obj k ≫ ·) (P.dual_tensorRight C' t)).symm := by
  let X : (M.tensorLeft E).obj k ≫ P.dual ((M.tensorRight C').obj t) ≅
      P.dual ((M.tensorRight C).obj t) ≫ (M.tensorLeft A).obj k :=
    eqToIso (congrArg ((M.tensorLeft E).obj k ≫ ·) (P.dual_tensorRight C' t)) ≪≫
      M.interchange (P.dual t) k ≪≫
      eqToIso (congrArg (· ≫ (M.tensorLeft A).obj k) (P.dual_tensorRight C t)).symm
  have h : mate P.toPlanarPivotal (M.interchange t k).hom ≫ X.hom = 𝟙 _ := by
    refine mate_comp_eq_id_of_unit P.toPlanarPivotal _ _ ?_
    have hu : ∀ D : B, (P.adj ((M.tensorRight D).obj t)).unit =
        eqToHom (M.tensorRight_id D A).symm ≫ (M.tensorRight D).map (P.adj t).unit ≫
          eqToHom ((M.tensorRight_comp D t (P.dual t)).trans
            (congrArg ((M.tensorRight D).obj t ≫ ·) (P.dual_tensorRight D t)).symm) := fun D => by
      have h1 := P.unit_tensorRight D t
      rw [← cancel_mono (eqToHom (congrArg ((M.tensorRight D).obj t ≫ ·)
        (P.dual_tensorRight D t))), h1]
      simp
    rw [hu, hu]
    have h := M.interchange_naturality_left (P.adj t).unit k
    rw [M.interchange_id_left, M.interchange_comp_left] at h
    simp only [X, bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, whiskerRightIso_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, eqToIso.hom, eqToIso.inv,
      comp_whiskerRight, whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom,
      id_whiskerRight, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
      Category.id_comp, Category.comp_id] at h ⊢
    replace h := h.symm
    rw [eqToHom_comp_iff] at h
    rw [h, whiskerRight_congr (P.dual_tensorRight C' t)]
    simp
  rw [← Iso.eq_comp_inv, Category.id_comp] at h
  rw [h]
  simp [X]

end DouglasReutter.Reorder
