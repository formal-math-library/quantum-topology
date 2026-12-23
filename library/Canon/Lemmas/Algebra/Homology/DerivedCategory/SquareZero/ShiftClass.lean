/-
Connecting maps and classes of shifted exact sequences.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.FourTermMap

/-!
# Connecting maps and classes of shifted exact sequences

Shifting a short exact sequence of complexes by `n` shifts its connecting map up to the sign
`(-1) ^ n`, hence the class of an exact sequence with four terms is shifted without a sign.

## Main results

* `CategoryTheory.shiftFunctorComm_hom_app_of_add`
* `DerivedCategory.triangleOfSESδ_shift`
* `CochainComplex.FourTerm.cls_shift`
-/

universe w v u

open CategoryTheory Category Limits

noncomputable section

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

set_option backward.isDefEq.respectTransparency false in
/-- The map out of a shifted cone to the quotient. -/
theorem mappingCone.shiftIso_hom_descShortComplex (S : ShortComplex (CochainComplex C ℤ))
    (n : ℤ) :
    (mappingCone.shiftIso S.f n).hom ≫
        mappingCone.descShortComplex (S.map (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n)) =
      (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n).map
        (mappingCone.descShortComplex S) := by
  ext p
  simp [mappingCone.shiftIso, mappingCone.descShortComplex,
    mappingCone.desc_f _ _ _ _ p (p + 1) rfl,
    mappingCone.desc_f _ _ _ _ (p + n) (p + 1 + n) (by omega)]
  exact (mappingCone.lift_f_snd_v_assoc _ _ _ _ _ _ _ _).trans (by
    simp [HomComplex.Cochain.shift_v'])

end CochainComplex

namespace CategoryTheory

/-- A shift by a sum commutes with a shift as the summands do. -/
theorem shiftFunctorComm_hom_app_of_add {D : Type*} [Category D] {M : Type*} [AddCommMonoid M]
    [HasShift D M] (a b c n : M) (h : a + b = c) (X : D) :
    (shiftFunctorComm D c n).hom.app X =
      ((shiftFunctorAdd' D a b c h).hom.app X)⟦n⟧' ≫
        (shiftFunctorComm D b n).hom.app (X⟦a⟧) ≫
          ((shiftFunctorComm D a n).hom.app X)⟦b⟧' ≫
            (shiftFunctorAdd' D a b c h).inv.app (X⟦n⟧) := by
  subst h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd, ← cancel_epi ((shiftFunctorComm D n (a + b)).hom.app X),
    shiftFunctorComm_hom_app_comp_shift_shiftFunctorAdd_hom_app_assoc,
    ← shiftFunctorComm_symm D n (a + b), ← shiftFunctorComm_symm D n b,
    ← shiftFunctorComm_symm D n a]
  simp only [Iso.symm_hom, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  simp

/-- A composite of two shifted maps, shifted. -/
theorem shift_comp_shiftFunctorAdd' {D : Type*} [Category D] {M : Type*} [AddCommMonoid M]
    [HasShift D M] (a b c n : M) (h : a + b = c) {X X' P P' Y Y' : D} (x : X' ⟶ X⟦n⟧)
    (v : X ⟶ P⟦b⟧) (u : P ⟶ Y⟦a⟧) (p : P' ≅ P⟦n⟧) (y : Y⟦n⟧ ⟶ Y') :
    (x ≫ (shiftFunctor D n).map v ≫ (shiftFunctorComm D b n).hom.app P ≫
        (shiftFunctor D b).map p.inv) ≫
        (shiftFunctor D b).map (p.hom ≫ (shiftFunctor D n).map u ≫
          (shiftFunctorComm D a n).hom.app Y ≫ (shiftFunctor D a).map y) ≫
          (shiftFunctorAdd' D a b c h).inv.app Y' =
      x ≫ (shiftFunctor D n).map (v ≫ u⟦b⟧' ≫ (shiftFunctorAdd' D a b c h).inv.app Y) ≫
        (shiftFunctorComm D c n).hom.app Y ≫ y⟦c⟧' := by
  have hu := (shiftFunctorComm D b n).hom.naturality u
  have hy := (shiftFunctorAdd' D a b c h).inv.naturality y
  simp only [Functor.comp_map] at hu hy
  simp only [shiftFunctorComm_hom_app_of_add a b c n h Y, Functor.map_comp, assoc, ← hy]
  rw [← Functor.map_comp_assoc (shiftFunctor D n) ((shiftFunctorAdd' D a b c h).inv.app Y),
    Iso.inv_hom_id_app, ← Functor.map_comp_assoc (shiftFunctor D b) p.inv, p.inv_hom_id]
  simp [reassoc_of% hu]

end CategoryTheory

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **The connecting map of a shifted sequence.** -/
theorem triangleOfSESδ_shift {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (n : ℤ)
    (hS' : (S.map (shiftFunctor (CochainComplex C ℤ) n)).ShortExact) :
    triangleOfSESδ hS' = n.negOnePow • ((Q.commShiftIso n).hom.app S.X₃ ≫
      (shiftFunctor (DerivedCategory C) n).map (triangleOfSESδ hS) ≫
        (shiftFunctorComm (DerivedCategory C) (1 : ℤ) n).hom.app (Q.obj S.X₁) ≫
          (shiftFunctor (DerivedCategory C) (1 : ℤ)).map ((Q.commShiftIso n).inv.app S.X₁)) := by
  have := CochainComplex.mappingCone.quasiIso_descShortComplex hS'
  let e := CochainComplex.mappingCone.shiftIso S.f n
  let p := CochainComplex.mappingCone.descShortComplex S
  let q : CochainComplex.mappingCone S.f ⟶ S.X₁⟦(1 : ℤ)⟧ :=
    (CochainComplex.mappingCone.triangle S.f).mor₃
  let p' : CochainComplex.mappingCone ((shiftFunctor _ n).map S.f) ⟶ S.X₃⟦n⟧ :=
    CochainComplex.mappingCone.descShortComplex (S.map (shiftFunctor (CochainComplex C ℤ) n))
  let q' : CochainComplex.mappingCone ((shiftFunctor _ n).map S.f) ⟶ S.X₁⟦n⟧⟦(1 : ℤ)⟧ :=
    (CochainComplex.mappingCone.triangle ((shiftFunctor (CochainComplex C ℤ) n).map S.f)).mor₃
  let cm := (shiftFunctorComm (CochainComplex C ℤ) (1 : ℤ) n).hom.app S.X₁
  have hc : n.negOnePow • ((shiftFunctor (CochainComplex C ℤ) n).map q ≫ cm) = e.hom ≫ q' := by
    refine Eq.trans ?_ ((CochainComplex.mappingCone.shiftTriangleIso S.f n).hom.comm₃.trans ?_)
    · dsimp [CochainComplex.mappingCone.shiftTriangleIso]
      erw [CategoryTheory.Functor.map_id, comp_id]
      rfl
    · rfl
  have hq : (shiftFunctor (CochainComplex C ℤ) n).map p = e.hom ≫ p' :=
    (CochainComplex.mappingCone.shiftIso_hom_descShortComplex S n).symm
  have : IsIso (Q.map ((shiftFunctor (CochainComplex C ℤ) n).map p)) := by
    rw [hq, Functor.map_comp]
    exact IsIso.comp_isIso' inferInstance (inferInstanceAs (IsIso (Q.map
      (CochainComplex.mappingCone.descShortComplex (S.map (shiftFunctor (CochainComplex C ℤ) n))))))
  refine (cancel_epi (Q.map ((shiftFunctor (CochainComplex C ℤ) n).map p))).1 ?_
  refine Eq.trans (b := Q.map (n.negOnePow • ((shiftFunctor (CochainComplex C ℤ) n).map q ≫ cm)) ≫
      (Q.commShiftIso (1 : ℤ)).hom.app ((shiftFunctor (CochainComplex C ℤ) n).obj S.X₁)) ?_ ?_
  · rw [hq, hc, Functor.map_comp, Functor.map_comp]
    exact (assoc _ _ _).trans ((congrArg (Q.map e.hom ≫ ·)
      (descShortComplex_triangleOfSESδ hS')).trans (assoc _ _ _).symm)
  · have hp := (Q.commShiftIso n).hom.naturality p
    have hm := (Q.commShiftIso n).hom.naturality q
    simp only [Functor.comp_map] at hp hm
    simp only [Units.smul_def, Functor.map_zsmul, Preadditive.zsmul_comp, cm]
    refine Eq.trans (congrArg ((n.negOnePow : ℤ) • ·) ?_) (Preadditive.comp_zsmul _ _ _).symm
    rw [Functor.map_comp, Functor.map_shiftFunctorComm, reassoc_of% hp, ← Functor.map_comp_assoc,
      descShortComplex_triangleOfSESδ, Functor.map_comp, assoc, assoc, assoc, assoc, assoc,
      Iso.inv_hom_id_app]
    erw [comp_id, reassoc_of% hm]
    exact congrArg _ (assoc _ _ _).symm

end DerivedCategory

namespace CochainComplex.FourTerm

open DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {Y X : CochainComplex C ℤ}

/-- **The class of a shifted sequence.** -/
theorem cls_shift (S : FourTerm Y X) (n : ℤ)
    (h₁ : ((ShortComplex.mk S.f S.p S.zero₁).map
      (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n)).ShortExact)
    (h₂ : ((ShortComplex.mk S.j S.g S.zero₂).map
      (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n)).ShortExact) :
    (S.map (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) h₁ h₂).cls =
      (Q.commShiftIso n).hom.app X ≫
        (CategoryTheory.shiftFunctor (DerivedCategory C) n).map S.cls ≫
          (shiftFunctorComm (DerivedCategory C) (2 : ℤ) n).hom.app (Q.obj Y) ≫
            (CategoryTheory.shiftFunctor (DerivedCategory C) (2 : ℤ)).map
              ((Q.commShiftIso n).inv.app Y) := by
  show triangleOfSESδ h₂ ≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).map (triangleOfSESδ h₁) ≫
    (CategoryTheory.shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) 1 2 (by norm_num)).inv.app _ = _
  rw [triangleOfSESδ_shift S.shortExact₁ n h₁, triangleOfSESδ_shift S.shortExact₂ n h₂]
  have hz {P₁ P₂ P₃ P₄ : DerivedCategory C} (f : P₁ ⟶ P₂⟦(1 : ℤ)⟧) (g : P₂ ⟶ P₃)
      (k : P₃⟦(1 : ℤ)⟧ ⟶ P₄) :
      (n.negOnePow • f) ≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).map (n.negOnePow • g) ≫ k =
        f ≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).map g ≫ k := by
    simp only [Units.smul_def, Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  exact (hz _ _ _).trans (shift_comp_shiftFunctorAdd' (1 : ℤ) 1 2 n (by norm_num) _ _ _
    ((Q.commShiftIso n).app S.P) _)

end CochainComplex.FourTerm

end
