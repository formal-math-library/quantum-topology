/-
The interchangers of a semistrict monoidal 2-category as squares for the planar adjunctions.
-/
import Canon.Lemmas.Bicategory.PlanarCrossing
import Canon.Lemmas.Bicategory.Semistrict.Basic

/-!
# Interchangers and planar adjunctions

For 1-morphisms `t : O ⟶ O'` and `f : Q ⟶ Q'` of a semistrict monoidal 2-category the
interchanger is a square on `t ⊠ Q`, `O' ⊠ f`, `O ⊠ f` and `t ⊠ Q'`.  Naturality carries the
units and counits of the chosen adjoints of `t` and of `f` around it.

## Main results

* `CategoryTheory.Bicategory.SemistrictMonoidal.PlanarPivotal.exists_eq_interchange_crossing`:
  a 2-morphism `(t ⊠ Q) ≫ A ⟶ (O ⊠ f) ≫ C` factors along the interchanger.
* `CategoryTheory.Bicategory.SemistrictMonoidal.PlanarPivotal.partialLoop_interchange`: the loop
  of `t ⊠ Q` slides over the interchanger.
* `CategoryTheory.Bicategory.PlanarPivotal.rightTrace_eq_rightTrace_partialLoop`: the right
  trace over a composite.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- The partial loop does not change when the returning 1-morphism is replaced by an equal one. -/
theorem partialLoop_congr {p : a ⟶ b} {q q' : b ⟶ a} (h : q = q') (η : 𝟙 b ⟶ q ≫ p)
    (ε : q ≫ p ⟶ 𝟙 b) {g g' : b ⟶ c} (α : p ≫ g ⟶ p ≫ g') :
    partialLoop (η ≫ eqToHom (congrArg (· ≫ p) h))
      (eqToHom (congrArg (· ≫ p) h.symm) ≫ ε) α = partialLoop η ε α := by
  subst h
  simp

/-- An adjunction with the right adjoint replaced by an equal 1-morphism. -/
theorem Adjunction.exists_congr_right {f : a ⟶ b} {u u' : b ⟶ a} (adj : f ⊣ u) (h : u = u') :
    ∃ adj' : f ⊣ u', adj'.unit = adj.unit ≫ eqToHom (congrArg (f ≫ ·) h) := by
  subst h
  exact ⟨adj, by simp⟩

/-- The right planar trace over a composite is the trace over the second factor of the partial
loop around the first. -/
theorem PlanarPivotal.rightTrace_eq_rightTrace_partialLoop (P : PlanarPivotal B) {p : a ⟶ b}
    {g : b ⟶ c} (α : p ≫ g ⟶ p ≫ g) :
    P.rightTrace α = P.rightTrace (partialLoop (P.unitL p) (P.adj p).counit α) := by
  rw [rightTrace_eq_loopTrace, unitL_comp, counit_comp', loopTrace_eqToHom (P.dual_comp p g),
    loopTrace_comp, ← rightTrace_eq_loopTrace]

namespace SemistrictMonoidal.PlanarPivotal

variable [Bicategory.Strict B] {M : SemistrictMonoidal B} (P : M.PlanarPivotal)
  {O O' Q Q' Z : B} (t : O ⟶ O') (f : Q ⟶ Q')

/-- The chosen unit of `f`, tensored with an object on the left. -/
abbrev leftUnit (A : B) :
    𝟙 (M.tensorObj A Q) ⟶ (M.tensorLeft A).obj f ≫ (M.tensorLeft A).obj (P.dual f) :=
  eqToHom (M.tensorLeft_id A Q).symm ≫ (M.tensorLeft A).map (P.adj f).unit ≫
    eqToHom (M.tensorLeft_comp A f (P.dual f))

/-- The unit of the loop around `t`, tensored with an object on the right. -/
abbrev loopUnit (A : B) :
    𝟙 (M.tensorObj O' A) ⟶ (M.tensorRight A).obj (P.dual t) ≫ (M.tensorRight A).obj t :=
  eqToHom (M.tensorRight_id A O').symm ≫ (M.tensorRight A).map (P.unitL t) ≫
    eqToHom (M.tensorRight_comp A (P.dual t) t)

/-- The counit of the loop around `t`, tensored with an object on the right. -/
abbrev loopCounit (A : B) :
    (M.tensorRight A).obj (P.dual t) ≫ (M.tensorRight A).obj t ⟶ 𝟙 (M.tensorObj O' A) :=
  eqToHom (M.tensorRight_comp A (P.dual t) t).symm ≫ (M.tensorRight A).map (P.adj t).counit ≫
    eqToHom (M.tensorRight_id A O')

/-- A 2-morphism from a composite with `t ⊠ Q` to one with `O ⊠ f` factors along the
interchanger through `f* ≫ A`. -/
theorem exists_eq_interchange_crossing {A : M.tensorObj O' Q ⟶ Z} {C : M.tensorObj O Q' ⟶ Z}
    (φ : (M.tensorRight Q).obj t ≫ A ⟶ (M.tensorLeft O).obj f ≫ C) :
    ∃ m : (M.tensorRight Q').obj t ≫ (M.tensorLeft O').obj (P.dual f) ≫ A ⟶ C,
      φ = (M.tensorRight Q).obj t ◁ (𝟙 A ⊗≫ P.leftUnit f O' ▷ A ⊗≫
          𝟙 ((M.tensorLeft O').obj f ≫ (M.tensorLeft O').obj (P.dual f) ≫ A)) ⊗≫
        (M.interchange t f).inv ▷ ((M.tensorLeft O').obj (P.dual f) ≫ A) ⊗≫
        (M.tensorLeft O).obj f ◁ m := by
  obtain ⟨adj, hadj⟩ :=
    (P.adj ((M.tensorLeft O).obj f)).exists_congr_right (P.dual_tensorLeft O f)
  refine exists_eq_crossing _ adj (P.leftUnit f O') (M.interchange t (P.dual f)).inv ?_ φ
  rw [hadj, P.unit_tensorLeft]
  have h := M.interchange_naturality_right t (P.adj f).unit
  rw [M.interchange_id_right, M.interchange_comp_right] at h
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, whiskerRightIso_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, eqToIso.hom, eqToIso.inv, comp_whiskerRight,
    whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom, id_whiskerRight,
    leftUnit, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Category.id_comp,
    Category.comp_id] at h ⊢
  replace h := h.symm
  rw [eqToHom_comp_iff] at h
  rw [h]
  simp

/-- The loop around `t ⊠ Q` slides over the interchanger to the loop around `t ⊠ Q'`. -/
theorem partialLoop_interchange {g g' : M.tensorObj O' Q' ⟶ Z}
    (γ : (M.tensorRight Q').obj t ≫ g ⟶ (M.tensorRight Q').obj t ≫ g') :
    partialLoop (P.unitL ((M.tensorRight Q).obj t)) (P.adj ((M.tensorRight Q).obj t)).counit
        (𝟙 ((M.tensorRight Q).obj t ≫ (M.tensorLeft O').obj f ≫ g) ⊗≫
          (M.interchange t f).inv ▷ g ⊗≫ (M.tensorLeft O).obj f ◁ γ ⊗≫
          (M.interchange t f).hom ▷ g' ⊗≫
          𝟙 ((M.tensorRight Q).obj t ≫ (M.tensorLeft O').obj f ≫ g')) =
      (M.tensorLeft O').obj f ◁ partialLoop (P.unitL ((M.tensorRight Q').obj t))
        (P.adj ((M.tensorRight Q').obj t)).counit γ := by
  have hU : ∀ A : B, P.unitL ((M.tensorRight A).obj t) = P.loopUnit t A ≫
      eqToHom (congrArg (· ≫ (M.tensorRight A).obj t) (P.dual_tensorRight A t).symm) := fun A => by
    rw [unitL_tensorRight]
    simp [loopUnit]
  have hC : ∀ A : B, (P.adj ((M.tensorRight A).obj t)).counit =
      eqToHom (congrArg (· ≫ (M.tensorRight A).obj t) (P.dual_tensorRight A t).symm.symm) ≫
        P.loopCounit t A := fun A => by
    rw [counit_tensorRight']
    simp [loopCounit]
  rw [hU, hC, partialLoop_congr (P.dual_tensorRight Q t).symm, hU, hC,
    partialLoop_congr (P.dual_tensorRight Q' t).symm]
  refine partialLoop_crossing _ _ _ _ _ _ _ (M.interchange (P.dual t) f).inv
    (M.interchange (P.dual t) f).hom_inv_id ?_ ?_ γ
  · have h := M.interchange_naturality_left (P.unitL t) f
    rw [M.interchange_id_left, M.interchange_comp_left] at h
    simp only [bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, whiskerRightIso_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, eqToIso.hom, eqToIso.inv, comp_whiskerRight,
      whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom, id_whiskerRight,
      loopUnit, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Category.id_comp,
      Category.comp_id] at h ⊢
    replace h := h.symm
    rw [eqToHom_comp_iff] at h
    rw [h]
    simp
  · have h := M.interchange_naturality_left (P.adj t).counit f
    rw [M.interchange_id_left, M.interchange_comp_left] at h
    simp only [bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, whiskerRightIso_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, eqToIso.hom, eqToIso.inv, comp_whiskerRight,
      whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom, id_whiskerRight,
      loopCounit, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Category.id_comp,
      Category.comp_id] at h ⊢
    rw [comp_eqToHom_iff] at h
    rw [h]
    simp

end SemistrictMonoidal.PlanarPivotal

end CategoryTheory.Bicategory
