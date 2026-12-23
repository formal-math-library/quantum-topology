import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# The short exact sequence of a mapping cone

For a map `φ : K ⟶ L` of cochain complexes of an abelian category the sequence
`L ⟶ cone φ ⟶ K⟦1⟧` is short exact, split in every degree. Every composable pair of a
distinguished triangle of the derived category is isomorphic to the image of such a sequence,
and the cone of an identity is zero there.

## Main results

* `CochainComplex.mappingCone.shortExact_coneShortComplex`.
* `DerivedCategory.isZero_Q_obj_mappingCone_id`.
* `DerivedCategory.exists_coneShortComplex_iso`.
-/

universe w v u

open CategoryTheory Category Limits Pretriangulated

noncomputable section

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace CochainComplex.mappingCone

open HomComplex

variable {K L : CochainComplex A ℤ} (φ : K ⟶ L)

/-- The sequence `L ⟶ cone φ ⟶ K⟦1⟧` of a map `φ : K ⟶ L`. -/
abbrev coneShortComplex : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (inr φ) (triangle φ).mor₃ (inr_triangleδ φ)

/-- The sequence of a mapping cone is short exact. -/
theorem shortExact_coneShortComplex : (coneShortComplex φ).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  let g : (mappingCone φ).X n ⟶ K.X (n + 1) := (triangle φ).mor₃.f n
  have hg : g = -((fst φ : Cochain (mappingCone φ) K 1).v n (n + 1) rfl) := by
    simp [g, triangle, Cochain.rightShift_v _ 1 0 _ n n (add_zero n) (n + 1) rfl]
    exact congrArg Neg.neg (Category.comp_id
      ((fst φ : Cochain (mappingCone φ) K 1).v n (n + 1) rfl))
  refine ShortComplex.Splitting.shortExact
    { r := (snd φ).v n n (add_zero n)
      s := -((inl φ).v (n + 1) n (by lia))
      f_r := inr_f_snd_v φ n
      s_g := ?_
      id := ?_ }
  · change (-((inl φ).v (n + 1) n _)) ≫ g = 𝟙 (K.X (n + 1))
    rw [hg, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    exact inl_v_fst_v φ (n + 1) n rfl
  · change (snd φ).v n n _ ≫ (inr φ).f n + g ≫ (-((inl φ).v (n + 1) n _)) =
      𝟙 ((mappingCone φ).X n)
    rw [hg, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, add_comm]
    exact id_X φ n (n + 1) rfl

end CochainComplex.mappingCone

namespace DerivedCategory

open CochainComplex

variable [HasDerivedCategory.{w} A]

/-- The cone of an identity is zero in the derived category. -/
theorem isZero_Q_obj_mappingCone_id (K : CochainComplex A ℤ) :
    IsZero (Q.obj (mappingCone (𝟙 K))) :=
  Triangle.isZero₃_of_isIso₁ _ (mappingCone_triangle_distinguished (𝟙 K))
    (show IsIso (Q.map (𝟙 K)) from inferInstance)

/-- The first two maps of a distinguished triangle of the derived category are isomorphic to the
images of the maps in the short exact sequence of a mapping cone. -/
theorem exists_coneShortComplex_iso {T : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) :
    ∃ (K L : CochainComplex A ℤ) (φ : K ⟶ L) (e₁ : T.obj₁ ≅ Q.obj L)
      (e₂ : T.obj₂ ≅ Q.obj (mappingCone φ)) (e₃ : T.obj₃ ≅ Q.obj (K⟦(1 : ℤ)⟧)),
      T.mor₁ ≫ e₂.hom = e₁.hom ≫ Q.map (mappingCone.inr φ) ∧
        T.mor₂ ≫ e₃.hom = e₂.hom ≫ Q.map (mappingCone.triangle φ).mor₃ := by
  obtain ⟨K, L, φ, ⟨e⟩⟩ := (mem_distTriang_iff _).1 (inv_rot_of_distTriang T hT)
  let r : T.invRotate.rotate ≅ T := (triangleRotation (DerivedCategory A)).counitIso.app T
  let e' := r.symm ≪≫ (rotate (DerivedCategory A)).mapIso e
  refine ⟨K, L, φ, Triangle.π₁.mapIso e', Triangle.π₂.mapIso e',
    Triangle.π₃.mapIso e' ≪≫ ((Q (C := A)).commShiftIso (1 : ℤ)).symm.app K,
    e'.hom.comm₁, ?_⟩
  have h : T.mor₂ ≫ e'.hom.hom₃ = e'.hom.hom₂ ≫
      Q.map (mappingCone.triangle φ).mor₃ ≫ ((Q (C := A)).commShiftIso (1 : ℤ)).hom.app K :=
    e'.hom.comm₂
  change T.mor₂ ≫ e'.hom.hom₃ ≫ ((Q (C := A)).commShiftIso (1 : ℤ)).inv.app K =
    e'.hom.hom₂ ≫ Q.map (mappingCone.triangle φ).mor₃
  refine (assoc _ _ _).symm.trans ((congrArg (fun m => m ≫
    ((Q (C := A)).commShiftIso (1 : ℤ)).inv.app K) h).trans ?_)
  exact (assoc _ _ _).trans (congrArg (e'.hom.hom₂ ≫ ·) ((assoc _ _ _).trans
    ((congrArg (Q.map (mappingCone.triangle φ).mor₃ ≫ ·)
      (((Q (C := A)).commShiftIso (1 : ℤ)).hom_inv_id_app K)).trans
      (comp_id _))))

end DerivedCategory
