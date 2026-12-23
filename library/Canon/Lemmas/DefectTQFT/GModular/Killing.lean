import Canon.Lemmas.DefectTQFT.GModular.Anomaly
import Canon.Lemmas.TensorCat.HomTrace

/-!
# The killing property of the Kirby colour of degree one

In a `G`-modular category a loop in the Kirby colour of degree `1` around a strand of degree `1`
is the dimension of the neutral component times the projection of the strand onto its unit part.

* `DefectTQFT.GModular.neutralLoop`: the loop in a colour around an object of degree `1`.
* `DefectTQFT.GModular.sum_scalarDim_mul_sTrace`: the killing identity of the S-matrix, read on
  a representative family of the category.
* `DefectTQFT.GModular.kirbyLoop_simple`: the loop in the Kirby colour around a simple object.
* `DefectTQFT.GModular.kirbyLoop_eq`: the loop around an object of degree `1` that is split into
  simple objects.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w w' v u

noncomputable section

namespace DefectTQFT.GModular

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C)

/-- The loop coloured by `X` around `Y`, both of degree `1`: the partial trace over `X` of the
double braiding. -/
def neutralLoop (X : C) (hX : S.grading.component 1 X) (Y : C) (hY : S.grading.component 1 Y) :
    Y ⟶ Y :=
  letI := PivotalCategoryB.leftDualPairing X
  Pivotal.rightPartialTrace X (Xᘁ : C)
    ((S.trivialBraiding Y hY X).hom ≫ (S.trivialBraiding X hX Y).hom)

/-- The loop around an object is natural. -/
theorem neutralLoop_naturality (X : C) (hX : S.grading.component 1 X) {Y Z : C}
    (hY : S.grading.component 1 Y) (hZ : S.grading.component 1 Z) (f : Y ⟶ Z) :
    f ≫ neutralLoop S X hX Z hZ = neutralLoop S X hX Y hY ≫ f := by
  let _ := PivotalCategoryB.leftDualPairing X
  rw [neutralLoop, neutralLoop, ← Pivotal.rightPartialTrace_comp_left,
    ← Pivotal.rightPartialTrace_comp_right,
    reassoc_of% S.trivialBraiding_naturality_left hY hZ f X,
    S.trivialBraiding_naturality_right X hX f, Category.assoc]

variable [IsSpherical C]

/-- The trace of a loop around an object is the trace of the double braiding. -/
theorem scalarTrace_neutralLoop (X : C) (hX : S.grading.component 1 X) (Y : C)
    (hY : S.grading.component 1 Y) :
    PivotalCategoryB.scalarTrace k (neutralLoop S X hX Y hY) =
      PivotalCategoryB.scalarTrace k
        ((S.trivialBraiding Y hY X).hom ≫ (S.trivialBraiding X hX Y).hom) := by
  rw [PivotalCategoryB.scalarTrace, PivotalCategoryB.scalarTrace,
    IsSpherical.leftTrace_eq_rightTrace, IsSpherical.leftTrace_eq_rightTrace,
    PivotalCategoryB.rightTrace_tensor]
  rfl

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] {S}
  (hS : S.IsGModular) {n : ℕ} {I : Fin n → C} (hI : S.grading.IsRepresentativeSimples k 1 I)
  {u : Fin n} (hu : I u = 𝟙_ C)

include hS hu

omit [IsSpherical C] in
/-- The killing identity: the traces of the double braidings with one simple object, weighted by
the dimensions, add up to zero unless that object is the unit. -/
theorem sum_scalarDim_mul_sTrace (j : Fin n) :
    ∑ i, PivotalCategoryB.scalarDim k (I i) * PivotalCategoryB.scalarTrace k
        ((S.trivialBraiding (I i) (hI.mem i) (I j)).hom ≫
          (S.trivialBraiding (I j) (hI.mem j) (I i)).hom) =
      if j = u then ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 else 0 := by
  classical
  have := hS.2.1
  have hM := isModular_neutral hS
  let P := S.grading.component 1
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := P.pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have : IsSpherical P.FullSubcategory :=
    P.isSpherical_fullSubcategory fun _ hX => S.grading.rightDual_mem hX
  have : IsFusion k P.FullSubcategory := hM.1.1
  obtain ⟨-, e, he⟩ := exists_equiv_simpleClass_neutral S hI
  let _ : Fintype (TensorCat.SimpleClass P.FullSubcategory) := Fintype.ofEquiv _ e
  let J : Fin n → P.FullSubcategory := fun i => ⟨I i, hI.mem i⟩
  have hd : ∀ i, ribbonScalarDim k (pivotalTwist P.FullSubcategory pivotalIso
      pivotalIso_naturality) (e i).out = PivotalCategoryB.scalarDim k (I i) := fun i => by
    rw [← ribbonScalarDim_eq_of_iso k _ (he i).some, ribbonScalarDim_pivotalTwist]
    exact endScalar_hom hS.1.unit_end _
  have heu : e u = TensorCat.SimpleClass.unit k P.FullSubcategory := by
    obtain ⟨w⟩ := TensorCat.SimpleClass.nonempty_unit_out_iso k (C := P.FullSubcategory)
    exact TensorCat.SimpleClass.eq_of_nonempty_out_iso
      ⟨(he u).some.symm ≪≫ P.isoMk (eqToIso hu) ≪≫ w.symm⟩
  have h := hM.1.2.sum_ribbonScalarDim_mul_sMatrix k (hM.isUnit_det_sMatrix k) (e j)
  rw [← heu, hM.1.premodularDim_eq_sum, ← Equiv.sum_comp e, ← Equiv.sum_comp e] at h
  simp only [e.injective.eq_iff] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congr_arg₂ (· * ·) (hd i).symm ?_)
    (h.trans (if_congr Iff.rfl (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (hd i)) rfl))
  rw [sMatrix, ← sPairing_congr _ (he i).some (he j).some, sPairing, ribbonTrace,
    pivotalTwist_hom_app_comp_drinfeldMorphism, PivotalCategoryB.scalarTrace]
  change _ = endScalar k (PivotalCategoryB.rightTrace ((β_ (J i) (J j)).hom ≫ (β_ (J j) (J i)).hom))
  rw [← IsSpherical.leftTrace_eq_rightTrace]
  exact (endScalar_hom (X := 𝟙_ P.FullSubcategory) hS.1.unit_end _).symm

/-- The loop in the Kirby colour of degree `1` around a simple object of degree `1` is the
dimension of the neutral component around the unit and zero around the others. -/
theorem kirbyLoop_simple (j : Fin n) :
    ∑ i, PivotalCategoryB.scalarDim k (I i) • neutralLoop S (I i) (hI.mem i) (I j) (hI.mem j) =
      (if j = u then ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 else 0) • 𝟙 (I j) := by
  have hU := hS.1.unit_end
  obtain ⟨c, hc⟩ := exists_smul_id_eq (hI.end_scalar j)
    (∑ i, PivotalCategoryB.scalarDim k (I i) • neutralLoop S (I i) (hI.mem i) (I j) (hI.mem j))
  have hd : PivotalCategoryB.scalarDim k (I j) ≠ 0 :=
    hS.1.scalarDim_ne_zero (id_ne_zero_of_bijective_algebraMap (hI.end_scalar j))
      fun f => (exists_smul_id_eq (hI.end_scalar j) f).imp fun _ hc => hc.symm
  let T : (I j ⟶ I j) →+ k :=
    { toFun := fun f => PivotalCategoryB.scalarTrace k f
      map_zero' := PivotalCategoryB.scalarTrace_zero k _
      map_add' := PivotalCategoryB.scalarTrace_add k hU }
  have h := congrArg T hc
  rw [map_sum] at h
  simp only [T, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PivotalCategoryB.scalarTrace_smul k hU,
    ← PivotalCategoryB.scalarDim_eq_scalarTrace_id, scalarTrace_neutralLoop] at h
  have hsum := sum_scalarDim_mul_sTrace hS hI hu j
  rw [Finset.sum_congr rfl fun i _ => by
    rw [PivotalCategoryB.scalarTrace_comp_comm]] at hsum
  rw [hsum] at h
  rw [← hc]
  refine congrArg (· • 𝟙 (I j)) ?_
  by_cases hj : j = u
  · rw [if_pos hj] at h ⊢
    refine mul_right_cancel₀ hd (h.trans ?_)
    rw [hj, hu, PivotalCategoryB.scalarDim_unit k hU, mul_one]
  · rw [if_neg hj] at h ⊢
    exact (mul_eq_zero.1 h).resolve_right hd

/-- The loop in the Kirby colour of degree `1` around an object of degree `1` split into simple
objects is the dimension of the neutral component times the projection onto the unit summands. -/
theorem kirbyLoop_eq {Y : C} (hY : S.grading.component 1 Y) {m : ℕ} {s : Fin m → Fin n}
    {p : ∀ a, Y ⟶ I (s a)} {q : ∀ a, I (s a) ⟶ Y} (htot : ∑ a, p a ≫ q a = 𝟙 Y) :
    ∑ i, PivotalCategoryB.scalarDim k (I i) • neutralLoop S (I i) (hI.mem i) Y hY =
      (∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2) •
        ∑ a ∈ Finset.univ.filter (fun a => s a = u), p a ≫ q a := by
  classical
  calc ∑ i, PivotalCategoryB.scalarDim k (I i) • neutralLoop S (I i) (hI.mem i) Y hY
      = ∑ a, p a ≫ (∑ i, PivotalCategoryB.scalarDim k (I i) •
          neutralLoop S (I i) (hI.mem i) (I (s a)) (hI.mem _)) ≫ q a := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
          ← neutralLoop_naturality S _ _ (hI.mem _) hY]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.smul_sum]
        simp only [← Category.assoc]
        rw [← Preadditive.sum_comp, htot, Category.id_comp]
    _ = _ := by
        rw [Finset.sum_filter, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [kirbyLoop_simple hS hI hu]
        split_ifs with h <;> simp

end DefectTQFT.GModular
