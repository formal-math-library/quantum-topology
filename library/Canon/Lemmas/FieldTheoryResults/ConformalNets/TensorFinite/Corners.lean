/-
Spatial tensor products cut by central families.
-/
import Canon.Lemmas.ConformalNet.Summand
import Canon.Lemmas.VonNeumann.CentralCorner.SpatialTensor
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal
import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation

/-!
# Spatial tensor products cut by central families

For central families of two nets the tensor product of the two projections onto the summands is
a normal homomorphism of spatial tensor products, intertwined by the inclusion of the tensor
product of the two ranges. So orthogonal central families of sum one decompose a spatial tensor
product as the product of the tensor products of the summands.

## Main results

* `FieldTheoryResults.ConformalNets.exists_cornerHom`: the homomorphism.
* `FieldTheoryResults.ConformalNets.bijective_cornerHoms`: the decomposition.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet ContinuousLinearMap

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net} (P : Net.CentralFamily A) (Q : Net.CentralFamily B) (I : Interval)

/-- The projection onto a summand, as a normal homomorphism. -/
def summandHom : NormalStarAlgHom (A.alg I).alg (P.summandAlg I).alg :=
  ⟨P.projection I, isNormalMap_cornerMap (P.proj_mem_centreAlgebra I)⟩

/-- The inclusion of the tensor product of the spaces of two summands. -/
abbrev cornerIncl : HilbertTensor (P.summandAlg I).space (Q.summandAlg I).space →L[ℂ]
    HilbertTensor (A.alg I).space (B.alg I).space :=
  tensorInclusion (P.proj I : (A.alg I).space →L[ℂ] (A.alg I).space)
    (Q.proj I : (B.alg I).space →L[ℂ] (B.alg I).space)

/-- The inclusion is an isometry. -/
theorem adjoint_cornerIncl_comp : (cornerIncl P Q I).adjoint ∘L cornerIncl P Q I = 1 :=
  adjoint_tensorInclusion_comp

/-- The inclusion followed by its adjoint is the product of the two projections. -/
theorem cornerIncl_comp_adjoint : cornerIncl P Q I ∘L (cornerIncl P Q I).adjoint =
    map (P.proj I).1 (Q.proj I).1 :=
  tensorInclusion_comp_adjoint (P.isStarProjection_coe I) (Q.isStarProjection_coe I)

/-- The inclusion carries `(x p) ⊗ 1` to `x ⊗ 1`. -/
theorem cornerIncl_comp_leftAmp (x : (A.alg I).Elements) :
    cornerIncl P Q I ∘L leftAmp (P.projection I x).1 = leftAmp x.1 ∘L cornerIncl P Q I :=
  map_comp_leftAmp (ContinuousLinearMap.ext fun _ => rfl)

/-- The inclusion carries `1 ⊗ (y q)` to `1 ⊗ y`. -/
theorem cornerIncl_comp_rightAmp (y : (B.alg I).Elements) :
    cornerIncl P Q I ∘L rightAmp (Q.projection I y).1 = rightAmp y.1 ∘L cornerIncl P Q I :=
  map_comp_rightAmp (ContinuousLinearMap.ext fun _ => rfl)

/-- **The tensor product of the two projections onto summands**, intertwined by the inclusion. -/
theorem exists_cornerHom :
    ∃ Φ : NormalStarAlgHom (spatialTensor (A.alg I).alg (B.alg I).alg)
        (spatialTensor (P.summandAlg I).alg (Q.summandAlg I).alg),
      (∀ x, Φ (leftFactor _ x) = leftFactor _ (P.projection I x)) ∧
        (∀ y, Φ (rightFactor _ y) = rightFactor _ (Q.projection I y)) ∧
          ∀ w, cornerIncl P Q I ∘L (Φ w).1 = w.1 ∘L cornerIncl P Q I := by
  obtain ⟨Φ, hl, hr⟩ := NormalStarAlgHom.exists_tensor (summandHom P I) (summandHom Q I)
  set W : HilbertTensor (P.summandAlg I).space (Q.summandAlg I).space →ₗᵢ[ℂ]
      HilbertTensor (A.alg I).space (B.alg I).space :=
    ⟨(cornerIncl P Q I).toLinearMap,
      (norm_map_iff_adjoint_comp_self _).2 (adjoint_cornerIncl_comp P Q I)⟩
  have hgen : ∀ s ∈ tensorGenerators (A.alg I).alg (B.alg I).alg,
      ∃ x : (spatialTensor (A.alg I).alg (B.alg I).alg).toStarSubalgebra, x.1 = s ∧
        (∀ v, W ((Φ x).1 v) = x.1 (W v)) ∧ ∀ v, W ((Φ (star x)).1 v) = (star x).1 (W v) := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · have key : ∀ a' : (A.alg I).Elements, ∀ v,
          W ((Φ (leftFactor _ a')).1 v) = (leftFactor (B.alg I).alg a').1 (W v) := fun a' v => by
        rw [hl]
        exact congr($(cornerIncl_comp_leftAmp P Q I a') v)
      have hs : star (leftFactor (B.alg I).alg (⟨a, ha⟩ : (A.alg I).Elements)) =
          leftFactor _ (star (⟨a, ha⟩ : (A.alg I).Elements)) :=
        Subtype.ext (show star (leftAmp a) = leftAmp (star a) by
          rw [leftAmp_eq_map, leftAmp_eq_map, star_map, star_one])
      exact ⟨leftFactor _ ⟨a, ha⟩, rfl, key _, by rw [hs]; exact key _⟩
    · have key : ∀ b' : (B.alg I).Elements, ∀ v,
          W ((Φ (rightFactor _ b')).1 v) = (rightFactor (A.alg I).alg b').1 (W v) := fun b' v => by
        rw [hr]
        exact congr($(cornerIncl_comp_rightAmp P Q I b') v)
      have hs : star (rightFactor (A.alg I).alg (⟨b, hb⟩ : (B.alg I).Elements)) =
          rightFactor _ (star (⟨b, hb⟩ : (B.alg I).Elements)) :=
        Subtype.ext (show star (rightAmp b) = rightAmp (star b) by
          rw [rightAmp_eq_map, rightAmp_eq_map, star_map, star_one])
      exact ⟨rightFactor _ ⟨b, hb⟩, rfl, key _, by rw [hs]; exact key _⟩
  obtain ⟨f, hf, hfW⟩ := exists_rep_of_isometry (le_refl (spatialTensor (A.alg I).alg _))
    (spatialTensor (A.alg I).alg (B.alg I).alg).toStarSubalgebra.subtype (isNormalMap_subtype _) W
    fun s hs => by
      obtain ⟨x, hx, hΦ, hΦ'⟩ := hgen s hs
      exact ⟨x, hx, fun v => ⟨⟨_, hΦ v⟩, _, hΦ' v⟩⟩
  have hfΦ : Φ.rep = f := IsNormalMap.eq_of_eqOn_generators le_rfl _ f Φ.isNormal hf fun s hs => by
    obtain ⟨x, hx, hΦ, -⟩ := hgen s hs
    exact ⟨x, hx, ContinuousLinearMap.ext fun v => W.injective ((hΦ v).trans (hfW x v).symm)⟩
  refine ⟨Φ, hl, hr, fun w => ContinuousLinearMap.ext fun v => ?_⟩
  exact (congrArg (fun g => W (g w v)) hfΦ).trans (hfW w v)

/-- An operator on the summands extends by zero into the spatial tensor product. -/
theorem cornerIncl_comp_mem
    {T : HilbertTensor (P.summandAlg I).space (Q.summandAlg I).space →L[ℂ]
      HilbertTensor (P.summandAlg I).space (Q.summandAlg I).space}
    (hT : T ∈ spatialTensor (P.summandAlg I).alg (Q.summandAlg I).alg) :
    cornerIncl P Q I ∘L T ∘L (cornerIncl P Q I).adjoint ∈
      spatialTensor (A.alg I).alg (B.alg I).alg :=
  tensorExtend_mem (P.proj_mem_centreAlgebra I) (P.isStarProjection_coe I)
    (Q.proj_mem_centreAlgebra I) (Q.isStarProjection_coe I) hT

variable {m n : ℕ} (P : Fin m → Net.CentralFamily A) (Q : Fin n → Net.CentralFamily B)

/-- The product projections sum to one. -/
theorem sum_cornerIncl_comp_adjoint (hP : ∑ i, (P i).proj I = 1) (hQ : ∑ j, (Q j).proj I = 1) :
    ∑ k : Fin m × Fin n, cornerIncl (P k.1) (Q k.2) I ∘L (cornerIncl (P k.1) (Q k.2) I).adjoint =
      1 := by
  have hP' : ∑ i, ((P i).proj I : (A.alg I).space →L[ℂ] (A.alg I).space) = 1 :=
    (AddSubmonoidClass.coe_finsetSum _ _).symm.trans (congrArg Subtype.val hP)
  have hQ' : ∑ j, ((Q j).proj I : (B.alg I).space →L[ℂ] (B.alg I).space) = 1 :=
    (AddSubmonoidClass.coe_finsetSum _ _).symm.trans (congrArg Subtype.val hQ)
  rw [Finset.sum_congr rfl fun k _ => cornerIncl_comp_adjoint (P k.1) (Q k.2) I]
  refine HilbertTensor.ext fun u v => ?_
  rw [_root_.sum_apply, one_apply_eq_self, Fintype.sum_prod_type]
  simp only [map_tensorVector]
  simp only [← tensorCLM_apply, ← map_sum, ← _root_.sum_apply, hQ', hP', one_apply_eq_self]

/-- Different product projections are orthogonal. -/
theorem adjoint_cornerIncl_comp_of_ne (hP : ∀ i i', i ≠ i' → (P i).proj I * (P i').proj I = 0)
    (hQ : ∀ j j', j ≠ j' → (Q j).proj I * (Q j').proj I = 0) {k l : Fin m × Fin n} (h : k ≠ l) :
    (cornerIncl (P k.1) (Q k.2) I).adjoint ∘L cornerIncl (P l.1) (Q l.2) I = 0 := by
  set V := cornerIncl (P k.1) (Q k.2) I
  set W := cornerIncl (P l.1) (Q l.2) I
  have hzero : (V ∘L V.adjoint) * (W ∘L W.adjoint) = 0 := by
    rw [cornerIncl_comp_adjoint (P k.1) (Q k.2) I, cornerIncl_comp_adjoint (P l.1) (Q l.2) I,
      ← HilbertTensor.map_mul]
    refine HilbertTensor.ext fun u v => ?_
    rw [map_tensorVector]
    by_cases h₁ : k.1 = l.1
    · have h₂ : k.2 ≠ l.2 := fun e => h (Prod.ext h₁ e)
      have e := congrArg Subtype.val (hQ _ _ h₂)
      rw [MulMemClass.coe_mul, ZeroMemClass.coe_zero] at e
      rw [e]
      simp [← tensorCLM_apply]
    · have e := congrArg Subtype.val (hP _ _ h₁)
      rw [MulMemClass.coe_mul, ZeroMemClass.coe_zero] at e
      rw [e]
      simp [← tensorCLM_apply]
  calc V.adjoint ∘L W = (V.adjoint ∘L V) ∘L (V.adjoint ∘L W) ∘L (W.adjoint ∘L W) := by
        rw [adjoint_cornerIncl_comp, adjoint_cornerIncl_comp]; rfl
    _ = V.adjoint ∘L ((V ∘L V.adjoint) * (W ∘L W.adjoint)) ∘L W := rfl
    _ = 0 := by rw [hzero, zero_comp, comp_zero]

/-- **Orthogonal central families of sum one decompose a spatial tensor product.** -/
theorem bijective_cornerHoms
    (hP : ∀ i i', i ≠ i' → (P i).proj I * (P i').proj I = 0) (hP₁ : ∑ i, (P i).proj I = 1)
    (hQ : ∀ j j', j ≠ j' → (Q j).proj I * (Q j').proj I = 0) (hQ₁ : ∑ j, (Q j).proj I = 1)
    (Φ : ∀ k : Fin m × Fin n, NormalStarAlgHom (spatialTensor (A.alg I).alg (B.alg I).alg)
      (spatialTensor ((P k.1).summandAlg I).alg ((Q k.2).summandAlg I).alg))
    (hΦ : ∀ k w, cornerIncl (P k.1) (Q k.2) I ∘L (Φ k w).1 =
      w.1 ∘L cornerIncl (P k.1) (Q k.2) I) :
    Function.Bijective fun w k => Φ k w := by
  classical
  have hone := sum_cornerIncl_comp_adjoint I P Q hP₁ hQ₁
  refine ⟨fun w w' e => Subtype.ext ?_, fun u => ?_⟩
  · have hW : ∀ k : Fin m × Fin n,
        w.1 ∘L cornerIncl (P k.1) (Q k.2) I = w'.1 ∘L cornerIncl (P k.1) (Q k.2) I :=
      fun k => by rw [← hΦ k w, ← hΦ k w', show Φ k w = Φ k w' from congrFun e k]
    rw [← comp_id w.1, ← comp_id w'.1, ← ContinuousLinearMap.one_def, ← hone, comp_finsetSum,
      comp_finsetSum]
    exact Finset.sum_congr rfl fun k _ => congrArg (· ∘L (cornerIncl (P k.1) (Q k.2) I).adjoint)
      (hW k)
  · let E : ∀ k : Fin m × Fin n,
        (spatialTensor (A.alg I).alg (B.alg I).alg).toStarSubalgebra := fun k =>
      ⟨_, cornerIncl_comp_mem (P k.1) (Q k.2) I (u k).2⟩
    have hE : ∀ k, (E k).1 = cornerIncl (P k.1) (Q k.2) I ∘L (u k).1 ∘L
        (cornerIncl (P k.1) (Q k.2) I).adjoint := fun k => rfl
    refine ⟨∑ k, E k, funext fun l => Subtype.ext ?_⟩
    have h₁ := congrArg ((cornerIncl (P l.1) (Q l.2) I).adjoint ∘L ·) (hΦ l (∑ k, E k))
    simp only [← ContinuousLinearMap.comp_assoc, adjoint_cornerIncl_comp,
      ContinuousLinearMap.one_def, id_comp] at h₁
    rw [h₁, AddSubmonoidClass.coe_finsetSum, comp_finsetSum, finsetSum_comp,
      Finset.sum_eq_single l]
    · rw [hE, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
        adjoint_cornerIncl_comp, ContinuousLinearMap.one_def, id_comp,
        ContinuousLinearMap.comp_assoc, adjoint_cornerIncl_comp, ContinuousLinearMap.one_def,
        comp_id]
    · intro k _ hk
      rw [hE, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
        adjoint_cornerIncl_comp_of_ne I P Q hP hQ hk.symm, zero_comp, zero_comp, zero_comp]
    · exact fun h => absurd (Finset.mem_univ l) h

end FieldTheoryResults.ConformalNets

end
