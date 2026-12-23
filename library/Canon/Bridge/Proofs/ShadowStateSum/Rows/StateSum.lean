import Canon.Bridge.Proofs.ShadowStateSum.Rows.RowStates
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Regions
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Bridge.Proofs.TensorCat.RibbonFusion

/-!
# The sum of a row over the colours of its classes is a state sum

With the bases of the vertex-and-edge factor at the pairs, the sum over the colours of the classes
of dimensions, framings and blocks is the state sum whose exponents are the triangles less edges
plus vertices of a class and the half turns of the framings and of the crossings.

## Main results

* `Canon.ShadowRow.exists_basis_rowSum_eq_shadowStateSum`: the row gives the state sum.
-/

noncomputable section

open CategoryTheory MonoidalCategory Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

open SlicedTangle StateSum
open ChainMail (closeRow)

universe w v u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (hK : IsSpineComplex T) {Q : Type} [Fintype Q] {region : Finset E → Q}
  (hbeside : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
    T.IsOrderedFace ![v, y, b] → region {v, y, a} = region {v, y, b})
  [Fintype (RowBlock ε F)] [Fintype (ThreeJoint ε F)] [Fintype (TwoJoint ε F)]
  [Fintype (Triangle T)]
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ a : SimpleClass C, HasScalarEnd_o k a.rep] [Fintype (SimpleClass C)]

section Colours

variable [IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C] {r : SimpleClass C → k}
  (hrib : TensorCat.IsRibbon (twistIso : 𝟭 C ≅ 𝟭 C))
  (htw : ∀ a : SimpleClass C, (twistIso : 𝟭 C ≅ 𝟭 C).hom.app a.rep = r a ^ 2 • 𝟙 a.rep)
  (hne : ∀ a, r a ≠ 0)

open Classical in
/-- The sum over the colours, for twists that are squares and dimensions that do not vanish. -/
theorem sum_colours_eq_shadowStateSum (n : Triangle T → ℤ)
    (hts : ∀ a : SimpleClass C, twistScalar k a.rep = r a ^ 2)
    (hdim : ∀ a : SimpleClass C,
      TensorCat.ribbonScalarDim k (twistIso : 𝟭 C ≅ 𝟭 C) a.rep = qdim k a.rep)
    (hd : ∀ a : SimpleClass C, qdim k a.rep ≠ 0) {g : Q → ℤ}
    (hg : ∀ Y, g Y = ∑ Δ with region Δ.1 = Y, (2 * n Δ + rowHalves ε F Δ)) :
    ∑ φ : Q → SimpleClass C,
        (∏ q, qdim k (φ q).rep ^
          (((Finset.univ.filter fun e : Triangle T => region e.1 = q).card : ℤ) -
            (Finset.univ.filter fun c =>
              region ((rowData ε F hK n).doublePair c).1.1 = q).card)) *
          (∏ e : Triangle T, twistScalar k (φ (region e.1)).rep ^ n e) *
          ∑ p : ∀ c, JointIndex ε F hK n region φ k c,
            ∏ ξ, blockValue ε F hK n region hbeside φ hrib htw hne p ξ =
      shadowStateSum k twistIso colourObj r ε F region (rowEuler T region) g := by
  have := finite_discVertex hK
  have := finite_germ hK
  let _ := Fintype.ofFinite (DiscVertex T)
  let _ := Fintype.ofFinite (Sector ε F)
  rw [shadowStateSum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [sum_prod_blockValue ε F hK n region hbeside φ hrib htw hne, finprod_eq_prod_of_fintype]
  have hcirc : ∏ x, qdim k (φ (region (circleTriangle ε F x).1)).rep = ∏ q : Q, qdim k (φ q).rep ^
      ((Finset.univ.filter fun x => region (circleTriangle ε F x).1 = q).card : ℤ) := by
    rw [← Finset.prod_fiberwise Finset.univ fun x => region (circleTriangle ε F x).1]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [zpow_natCast, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  have hturns : (∏ e : Triangle T, twistScalar k (φ (region e.1)).rep ^ n e) *
      ∏ Δ : Triangle T, r (φ (region Δ.1)) ^ rowHalves ε F Δ = ∏ q : Q, r (φ q) ^ g q := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_fiberwise Finset.univ fun Δ : Triangle T =>
      region Δ.1]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [hg, ← prod_zpow_eq_zpow_sum (hne _)]
    refine Finset.prod_congr rfl fun Δ hΔ => ?_
    rw [(Finset.mem_filter.1 hΔ).2, hts, zpow_add₀ (hne _), zpow_mul, zpow_two, sq]
  simp only [← card_region_sub_doublePair ε F hK hbeside n, zpow_add₀ (hd _), hdim,
    Finset.prod_mul_distrib, ← hcirc, ← hturns]
  ring

end Colours

open Classical in
/-- **The row gives the state sum.** With suitable bases at the pairs, the sum over the colours of
the classes of dimensions, framings and blocks is the state sum for the count of each class and
the half turns `g`. -/
theorem exists_basis_rowSum_eq_shadowStateSum {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.otherTwist C = θ)
    (n : Triangle T → ℤ) {r : TensorCat.SimpleClass C → k}
    (hr : ∀ i, r i ^ 2 = TensorCat.twistScalar k θ i.out) {g : Q → ℤ}
    (hg : ∀ Y, g Y = ∑ Δ with region Δ.1 = Y, (2 * n Δ + rowHalves ε F Δ)) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∃ (ι : (Q → SimpleClass C) → ThreeJoint ε F → Type v) (_ : ∀ φ c, Fintype (ι φ c))
      (b : ∀ φ c, Module.Basis (ι φ c) k (𝟙_ C ⟶ endsObject (fun Z : C => Z)
        (regionEnds (rowData ε F hK n).threeEnds (rowData ε F hK n).doublePair
          (fun c => (rowData ε F hK n).dir (.inr c) 1) (fun Δ : Triangle T => region Δ.1) φ
          (.inl c)))),
        ∑ φ : Q → SimpleClass C,
          (∏ q, qdim k (φ q).rep ^
            (((Finset.univ.filter fun e : Triangle T => region e.1 = q).card : ℤ) -
              (Finset.univ.filter fun c =>
                region ((rowData ε F hK n).doublePair c).1.1 = q).card)) *
            (∏ e : Triangle T, twistScalar k (φ (region e.1)).rep ^ n e) *
            ∑ p : ∀ c, ι φ c, ∏ ξ, endScalar k (X := 𝟙_ C)
              (((rowData ε F hK n).regionBlock (slots_rowData_inr ε F hK n)
                  (dir_rowData_inr ε F hK n) (fun Δ : Triangle T => region Δ.1)
                  (fun q => (φ q).rep) ξ).eval (fun Z => Z) (noCouponMap fun Z : C => Z) ≫
                closeRow (fun Z => Z)
                  (sideEnds (regionEnds (rowData ε F hK n).threeEnds (rowData ε F hK n).doublePair
                    (fun c => (rowData ε F hK n).dir (.inr c) 1)
                    (fun Δ : Triangle T => region Δ.1) φ))
                  (regionFunctional (rowData ε F hK n).threeEnds (rowData ε F hK n).doublePair
                    (fun c => (rowData ε F hK n).dir (.inr c) 1) (fun Δ : Triangle T => region Δ.1)
                    (region_doublePair ε F hK n hbeside) φ
                    (fun c => traceDual (b φ c) (p c)) (fun c => b φ c (p c)))
                  ((rowData ε F hK n).blockSides ξ)) =
          shadowStateSum k θ (TensorCat.SimpleClass.out (C := C)) r ε F region
            (rowEuler T region) g := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := TensorCat.IsFusion.of_otherFusionCategory k C
  have := simple_unit k (C := C)
  obtain rfl : (twistIso : 𝟭 C ≅ 𝟭 C) = θ := Eq.trans (Iso.ext rfl) hθ
  have hrib : TensorCat.IsRibbon (twistIso : 𝟭 C ≅ 𝟭 C) :=
    hθ ▸ TensorCat.isRibbon_otherTwist C
  have hts : ∀ a : SimpleClass C,
      twistScalar k a.rep = r (TensorCat.otherSimpleClassEquiv a) ^ 2 := fun a => by
    rw [hr]
    have h := TensorCat.otherTwistScalar_eq k (TensorCat.isRibbon_otherTwist C) a.rep
    rw [TensorCat.toOtherRibbonCategory_otherTwist, hθ] at h
    exact h
  have htw : ∀ a : SimpleClass C, (twistIso : 𝟭 C ≅ 𝟭 C).hom.app a.rep =
      r (TensorCat.otherSimpleClassEquiv a) ^ 2 • 𝟙 a.rep := fun a => by
    rw [← hts]
    exact (endScalar_smul_id (X := a.rep) _).symm
  have hne : ∀ a : SimpleClass C, r (TensorCat.otherSimpleClassEquiv a) ≠ 0 := fun a h0 => by
    have h := htw a
    rw [h0, zero_pow two_ne_zero, zero_smul] at h
    exact id_nonzero a.rep ((Iso.hom_inv_id_app (twistIso : 𝟭 C ≅ 𝟭 C) a.rep).symm.trans
      (by rw [h, Limits.zero_comp]))
  have hdim : ∀ a : SimpleClass C,
      TensorCat.ribbonScalarDim k (twistIso : 𝟭 C ≅ 𝟭 C) a.rep = qdim k a.rep := fun a => by
    have h := TensorCat.qdim_eq_ribbonScalarDim k (TensorCat.isRibbon_otherTwist C) a.rep
    rw [TensorCat.toOtherRibbonCategory_otherTwist, hθ] at h
    exact h.symm
  refine ⟨fun φ c => JointIndex ε F hK n region φ k c,
    fun φ c => fintypeJointIndex ε F hK n region φ c,
    fun φ c => jointBasis ε F hK n region hbeside φ hrib htw hne c, ?_⟩
  exact sum_colours_eq_shadowStateSum ε F hK hbeside hrib htw hne n hts hdim
    (fun a => qdim_ne_zero (k := k) a.rep (id_nonzero _)) hg

end Canon.ShadowRow

end
