import Canon.Lemmas.Algebra.Homology.TotalFunctorShift
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# The total complex of a mapping cone

For a morphism `φ` of bicomplexes indexed by the integers, the total complex of the cone of `φ`
in the first direction is the cone of the morphism of total complexes, compatibly with the
triangles of the two cones.

## Main results

* `HomologicalComplex₂.totalConeIso`
* `HomologicalComplex₂.mapTriangleTotalIso`
-/

noncomputable section

open CategoryTheory Limits ComplexShape CochainComplex CochainComplex.HomComplex
  HomologicalComplex₂ Pretriangulated

universe v u

namespace HomologicalComplex₂

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [∀ K : HomologicalComplex₂ C (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {K L : HomologicalComplex₂ C (up ℤ) (up ℤ)} (φ : K ⟶ L)

instance : HasBinaryBiproducts (CochainComplex C ℤ) := ⟨fun _ _ => inferInstance⟩

/-- The cone of a morphism of bicomplexes, in the first direction. -/
abbrev cone₁ : HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  mappingCone (C := CochainComplex C ℤ) φ

/-- The inclusion of the source, of degree `-1`, into the total complex of the cone. -/
def totalConeInl : Cochain (K.total (up ℤ)) ((cone₁ φ).total (up ℤ)) (-1) :=
  Cochain.mk fun n m h => K.totalDesc fun p q hpq =>
    ((mappingCone.inl (C := CochainComplex C ℤ) φ).v p (p - 1) (by omega)).f q ≫
      (cone₁ φ).ιTotal (up ℤ) (p - 1) q m (by change p + q = n at hpq; change p - 1 + q = m; omega)

@[reassoc]
lemma ι_totalConeInl_v (p q n m : ℤ) (hpq : p + q = n) (hnm : n + (-1) = m) (p' : ℤ)
    (hp' : p + (-1) = p') :
    K.ιTotal (up ℤ) p q n hpq ≫ (totalConeInl φ).v n m hnm =
      ((mappingCone.inl (C := CochainComplex C ℤ) φ).v p p' hp').f q ≫
        (cone₁ φ).ιTotal (up ℤ) p' q m (by change p' + q = m; omega) := by
  obtain rfl : p' = p - 1 := by omega
  exact K.ι_totalDesc (c₁₂ := up ℤ) (fun p q hpq => ((mappingCone.inl (C := CochainComplex C ℤ) φ).v p (p - 1) (by omega)).f q ≫
      (cone₁ φ).ιTotal (up ℤ) (p - 1) q m (by change p + q = n at hpq; change p - 1 + q = m; omega)) p q hpq

lemma δ_totalConeInl :
    δ (-1) 0 (totalConeInl φ) = Cochain.ofHom (total.map φ (up ℤ) ≫
      total.map (mappingCone.inr (C := CochainComplex C ℤ) φ) (up ℤ)) := by
  ext n p q h
  change p + q = n at h
  rw [δ_v (-1) 0 (by omega) _ n n (by omega) (n - 1) (n + 1) rfl rfl, Int.negOnePow_zero, one_smul,
    Cochain.ofHom_v, Preadditive.comp_add,
    ι_totalConeInl_v_assoc φ p q n (n - 1) h (by omega) (p - 1) (by omega)]
  simp only [total_d, Preadditive.comp_add, Preadditive.add_comp, ι_D₁, ι_D₂, ι_D₁_assoc,
    ι_D₂_assoc]
  rw [d₁_eq _ _ (show (up ℤ).Rel (p - 1) p from by change p - 1 + 1 = p; omega) q n h,
    d₂_eq _ _ (p - 1) (show (up ℤ).Rel q (q + 1) from rfl) n (by change p - 1 + (q + 1) = n; omega),
    d₁_eq _ _ (show (up ℤ).Rel p (p + 1) from rfl) q (n + 1) (by change p + 1 + q = n + 1; omega),
    d₂_eq _ _ p (show (up ℤ).Rel q (q + 1) from rfl) (n + 1) (by change p + (q + 1) = n + 1; omega)]
  simp only [ε₁_def, ε₂_def, Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
    ι_totalConeInl_v φ (p + 1) q (n + 1) n (by omega) (by omega) p (by omega),
    ι_totalConeInl_v φ p (q + 1) (n + 1) n (by omega) (by omega) (p - 1) (by omega),
    HomologicalComplex.comp_f, ιTotal_map_assoc, ιTotal_map, one_smul]
  rw [← HomologicalComplex.comp_f_assoc, mappingCone.inl_v_d φ p (p - 1) (p + 1) (by omega)
    (by omega)]
  simp [Int.negOnePow_sub, ← HomologicalComplex.Hom.comm_assoc]
  abel

/-- The comparison from the cone of the total complexes to the total complex of the cone. -/
def totalConeHom : mappingCone (total.map φ (up ℤ)) ⟶ (cone₁ φ).total (up ℤ) :=
  mappingCone.desc _ (totalConeInl φ)
    (total.map (mappingCone.inr (C := CochainComplex C ℤ) φ) (up ℤ)) (δ_totalConeInl φ)

/-- The inverse comparison in degree `n`. -/
def totalConeInvX (n : ℤ) :
    ((cone₁ φ).total (up ℤ)).X n ⟶ (mappingCone (total.map φ (up ℤ))).X n :=
  (cone₁ φ).totalDesc fun p q h =>
    ((mappingCone.fst (C := CochainComplex C ℤ) φ).1.v p (p + 1) rfl).f q ≫
        K.ιTotal (up ℤ) (p + 1) q (n + 1)
          (by change p + q = n at h; change p + 1 + q = n + 1; omega) ≫
          (mappingCone.inl (total.map φ (up ℤ))).v (n + 1) n (by omega) +
      ((mappingCone.snd (C := CochainComplex C ℤ) φ).v p p (add_zero p)).f q ≫
        L.ιTotal (up ℤ) p q n h ≫ (mappingCone.inr (total.map φ (up ℤ))).f n

lemma ι_totalConeInvX (p q n p' : ℤ) (h : p + q = n) (hp' : p + 1 = p') :
    (cone₁ φ).ιTotal (up ℤ) p q n h ≫ totalConeInvX φ n =
      ((mappingCone.fst (C := CochainComplex C ℤ) φ).1.v p p' hp').f q ≫
          K.ιTotal (up ℤ) p' q (n + 1) (by change p' + q = n + 1; omega) ≫
            (mappingCone.inl (total.map φ (up ℤ))).v (n + 1) n (by omega) +
        ((mappingCone.snd (C := CochainComplex C ℤ) φ).v p p (add_zero p)).f q ≫
          L.ιTotal (up ℤ) p q n h ≫ (mappingCone.inr (total.map φ (up ℤ))).f n := by
  subst hp'
  rw [totalConeInvX, ι_totalDesc]

instance isIso_totalConeHom : IsIso (totalConeHom φ) := by
  have : ∀ n, IsIso ((totalConeHom φ).f n) := fun n => by
    refine ⟨totalConeInvX φ n, ?_, ?_⟩
    · refine mappingCone.ext_from _ (n + 1) n rfl (total.hom_ext _ fun p q h => ?_)
        (total.hom_ext _ fun p q h => ?_)
      · change p + q = n + 1 at h
        rw [totalConeHom, mappingCone.inl_v_desc_f_assoc,
          ι_totalConeInl_v_assoc φ p q (n + 1) n h (by omega) (p - 1) (by omega),
          ι_totalConeInvX φ (p - 1) q n p (by omega) (by omega)]
        simp only [Preadditive.comp_add, ← HomologicalComplex.comp_f_assoc]
        simp
      · rw [totalConeHom, mappingCone.inr_f_desc_f_assoc, ιTotal_map_assoc, totalConeInvX,
          ι_totalDesc]
        simp only [Preadditive.comp_add, ← HomologicalComplex.comp_f_assoc]
        simp
    · refine total.hom_ext _ fun p q h => ?_
      change p + q = n at h
      rw [totalConeInvX, ι_totalDesc_assoc, totalConeHom, Preadditive.add_comp]
      simp only [Category.assoc, mappingCone.inl_v_desc_f, mappingCone.inr_f_desc_f, ιTotal_map,
        ι_totalConeInl_v φ (p + 1) q (n + 1) n (by omega) (by omega) p (by omega),
        ← HomologicalComplex.comp_f_assoc, Category.comp_id]
      rw [← Preadditive.add_comp, ← HomologicalComplex.add_f_apply, mappingCone.id_X (C := CochainComplex C ℤ) φ p (p + 1) rfl]
      simp
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The total complex of a cone is the cone of the total complexes. -/
def totalConeIso : mappingCone (total.map φ (up ℤ)) ≅ (cone₁ φ).total (up ℤ) :=
  asIso (totalConeHom φ)

set_option backward.isDefEq.respectTransparency false in
/-- The total complex functor maps the triangle of a cone to the triangle of the cone. -/
def mapTriangleTotalIso :
    mappingCone.triangle (total.map φ (up ℤ)) ≅
      (totalFunctor C (up ℤ) (up ℤ) (up ℤ)).mapTriangle.obj
        (mappingCone.triangle (C := CochainComplex C ℤ) φ) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (totalConeIso φ) (by simp; rfl)
    (by simp [totalConeIso, totalConeHom]; rfl) (by
      ext n : 1
      refine mappingCone.ext_from _ (n + 1) n rfl (total.hom_ext _ fun p q h => ?_) ?_
      · change p + q = n + 1 at h
        simp [totalConeIso, totalConeHom,
          ι_totalConeInl_v_assoc φ p q (n + 1) n h (by omega) (p - 1) (by omega)]
        erw [ιTotal_map_assoc, ← HomologicalComplex.comp_f_assoc,
          mappingCone.inl_v_triangle_mor₃_f, ι_totalShift₁Iso_hom_f K 1 (p - 1) q n (by omega)
            p (by omega) (n + 1) rfl]
        simp [shiftFunctor₁XXIso, shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq,
          HomologicalComplex.eqToHom_f]
      · refine total.hom_ext _ fun p q h => ?_
        simp [totalConeIso, totalConeHom]
        erw [ιTotal_map_assoc, ← HomologicalComplex.comp_f_assoc,
          mappingCone.inr_f_triangle_mor₃_f]
        simp)

end HomologicalComplex₂
