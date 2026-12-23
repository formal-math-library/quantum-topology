/-
The counit sector as a bimodule of four arcs.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleIndex
import Canon.Lemmas.ConformalNet.Dual.CounitSector
import Canon.Lemmas.VonNeumann.DualizableIndex

/-!
# The counit sector as four arcs

As a bimodule over its two halves the counit sector is the vacuum circle cut at `-1/2`, `1/2`,
`3/2` and `5/2`: two opposite arcs act from the left and the other two from the right.

## Main results

* `ConformalNet.Net.IsEvaluation.leftImage_counitSector`: the image of the left action.
* `ConformalNet.Net.IsEvaluation.rightCommutant_counitSector`: the commutant of the right action.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A T : Net}

/-- Halving is onto. -/
theorem IsConformal.surjective_map_toHalved (hA : A.IsConformal) (J : Interval) (c : ℝ) :
    Function.Surjective (A.map (J.toHalved c)) :=
  hA.map_surjective_of_range _ (J.isPreserving_toHalved c) (J.range_toHalved c)

namespace CircleRep

variable (C : CircleRep A)

/-- The algebra of two arcs depends only on their points of the circle. -/
theorem twoArcs_congr {P Q P' Q' : Interval} (hP : P.hi - P.lo < 4) (hQ : Q.hi - Q.lo < 4)
    (hP' : P'.hi - P'.lo < 4) (hQ' : Q'.hi - Q'.lo < 4) (e₁ : P = P') (e₂ : Q = Q') :
    C.twoArcs P Q hP hQ = C.twoArcs P' Q' hP' hQ' := by
  subst e₁ e₂
  rfl

/-- The order of the two arcs does not matter. -/
theorem twoArcs_comm {P Q : Interval} (hP : P.hi - P.lo < 4) (hQ : Q.hi - Q.lo < 4) :
    C.twoArcs P Q hP hQ = C.twoArcs Q P hQ hP :=
  congrArg generated (Set.union_comm _ _)

section Pair

variable (hA : A.IsConformal) {R M N : VonNeumannAlgCat.{0}} {P Q : Interval}
  (h : P.Separated Q) (a : NormalStarAlgHom M.alg (A.alg P).alg)
  (b : NormalStarAlgHom N.alg (A.alg Q).alg)
  (e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg))

/-- Onto maps make a pair represent the algebra of its two arcs. -/
theorem mem_twoArcs_iff_exists_pairRep (ha : Function.Surjective a.toStarAlgHom)
    (hb : Function.Surjective b.toStarAlgHom) (he : Function.Bijective e.toStarAlgHom)
    (z : C.space →L[ℂ] C.space) :
    z ∈ C.twoArcs P Q h.left_length h.right_length ↔ ∃ w, C.pairRep hA h a b (e w) = z := by
  let f : R.Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space) :=
    (C.pairRep hA h (M := M) (N := N) a b).comp e.toStarAlgHom
  have hf : IsNormalMap fun w => f w := (C.pairRep_normal hA h a b).comp e
  refine ⟨fun hz => ?_, ?_⟩
  · have hle : C.twoArcs P Q h.left_length h.right_length ≤ IsNormalMap.range f hf := by
      refine generated_le (union_subset (fun t ht => ?_) fun t ht => ?_)
      · obtain ⟨u, rfl⟩ := IsNormalMap.mem_range.1 ht
        obtain ⟨x, rfl⟩ := ha u
        obtain ⟨w, hw⟩ := he.2 (leftFactor _ x)
        exact IsNormalMap.mem_range.2
          ⟨w, (congrArg (C.pairRep hA h a b) hw).trans (C.pairRep_left hA h a b x)⟩
      · obtain ⟨u, rfl⟩ := IsNormalMap.mem_range.1 ht
        obtain ⟨y, rfl⟩ := hb u
        obtain ⟨w, hw⟩ := he.2 (rightFactor _ y)
        exact IsNormalMap.mem_range.2
          ⟨w, (congrArg (C.pairRep hA h a b) hw).trans (C.pairRep_right hA h a b y)⟩
    exact IsNormalMap.mem_range.1 (hle hz)
  · rintro ⟨w, rfl⟩
    refine IsNormalMap.apply_mem_of_generators
      (M := spatialTensor M.alg N.alg) (S := tensorGenerators M.alg N.alg) le_rfl
      (C.pairRep hA h a b) (C.pairRep_normal hA h a b) _ ?_ (e w)
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨leftFactor _ ⟨x, hx⟩, rfl, mem_of_eq_of_mem (C.pairRep_left hA h a b _)
        (subset_generated _ (.inl (C.act_mem_algebra _ _ _)))⟩
    · exact ⟨rightFactor _ ⟨y, hy⟩, rfl, mem_of_eq_of_mem (C.pairRep_right hA h a b _)
        (subset_generated _ (.inr (C.act_mem_algebra _ _ _)))⟩

end Pair

end CircleRep

namespace IsEvaluation

variable {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
    {s : BicolouredNet trivial T}
  (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  {ρ : TensorProduct T trivial T} {κ : TensorProduct trivial T T} {F : BicolouredNet T T}
  (tp : BicolouredNet.TensorProduct ρ κ r s F)
  (hA : A.IsConformal) (C : CircleRep A) (hu : UnitsStandard ρ κ)

/-- The arcs around the two defect points of the folded defects. -/
theorem halved_standard :
    BiInterval.standard.mirrorWhite.oriented.halved 0 = ⟨-1 / 2, 1 / 2, by norm_num⟩ ∧
      BiInterval.standard.mirrorBlack.oriented.halved 2 = ⟨3 / 2, 5 / 2, by norm_num⟩ := by
  constructor <;> ext <;>
    simp only [Interval.halved_lo, Interval.halved_hi, BiInterval.mirrorWhite_oriented_lo,
      BiInterval.mirrorWhite_oriented_hi, BiInterval.mirrorBlack_oriented_lo,
      BiInterval.mirrorBlack_oriented_hi] <;>
    norm_num [BiInterval.standard]

/-- **The left action is that of the arcs around the defect points.** -/
theorem leftImage_counitSector (h₁ : (1 / 2 : ℝ) - -1 / 2 < 4) (h₃ : (5 / 2 : ℝ) - 3 / 2 < 4) :
    (counitSector hr hs tp hA C hu).toBimodule.leftImage =
      C.twoArcs ⟨-1 / 2, 1 / 2, by norm_num⟩ ⟨3 / 2, 5 / 2, by norm_num⟩ h₁ h₃ := by
  refine (SetLike.ext fun z => ?_).trans (C.twoArcs_congr
    BiInterval.isUpper_standard.separated_halved.left_length
    BiInterval.isUpper_standard.separated_halved.right_length h₁ h₃
    halved_standard.1 halved_standard.2)
  refine Iff.trans IsNormalMap.mem_range (C.mem_twoArcs_iff_exists_pairRep hA _ _ _ _
    ((hA.surjective_map_toHalved _ 0).comp (hr.fold_bijective _).2)
    ((hA.surjective_map_toHalved _ 2).comp (hs.fold_bijective _).2) (tp.bijective _) z).symm

/-- **The right action is that of the arcs between them.** -/
theorem rightCommutant_counitSector (h₂ : (3 / 2 : ℝ) - 1 / 2 < 4)
    (h₄ : (7 / 2 : ℝ) - 5 / 2 < 4) :
    (counitSector hr hs tp hA C hu).toBimodule.rightCommutant =
      (C.twoArcs ⟨1 / 2, 3 / 2, by norm_num⟩ ⟨5 / 2, 7 / 2, by norm_num⟩ h₂ h₄).commutant := by
  set L := BiInterval.standard.reverse with hL
  have hl : L.IsLower := BiInterval.isLower_standard_reverse
  have hP : (L.oriented.halved (-1)) = ⟨-3 / 2, -1 / 2, by norm_num⟩ := by
    ext <;> simp only [Interval.halved_lo, Interval.halved_hi, hl.oriented_lo, hl.oriented_hi] <;>
      norm_num [hL, BiInterval.standard, BiInterval.reverse]
  have hQ : (L.oriented.reverse.halved 1) = ⟨1 / 2, 3 / 2, by norm_num⟩ := by
    ext <;> simp only [Interval.halved_lo, Interval.halved_hi, Interval.reverse, hl.oriented_lo,
      hl.oriented_hi] <;> norm_num [hL, BiInterval.standard, BiInterval.reverse]
  have h₀ : (-1 / 2 : ℝ) - -3 / 2 < 4 := by norm_num
  have harcs : C.twoArcs (L.oriented.halved (-1)) (L.oriented.reverse.halved 1)
      hl.separated_halved.left_length hl.separated_halved.right_length =
      C.twoArcs ⟨1 / 2, 3 / 2, by norm_num⟩ ⟨5 / 2, 7 / 2, by norm_num⟩ h₂ h₄ := by
    rw [C.twoArcs_congr _ _ h₀ h₂ hP hQ, C.twoArcs_comm]
    refine congrArg generated (congrArg₂ (· ∪ ·) rfl (congrArg _ ?_))
    exact (C.algebra_translate h₀ h₄ (by norm_num) (by norm_num)).symm
  have hflip : Function.Surjective ((BicolouredNet.identity T).map BiInterval.standard.flip) := by
    intro w
    let g : BiInterval.Emb BiInterval.standard.reverse BiInterval.standard :=
      BiInterval.standard.reverse.flip
    refine ⟨(BicolouredNet.identity T).map g w,
      ((BicolouredNet.identity T).map_comp BiInterval.standard.flip g w).symm.trans ?_⟩
    exact (BicolouredNet.identity T).map_id _ w
  have hrange : ∀ g : C.space →L[ℂ] C.space,
      g ∈ C.twoArcs ⟨1 / 2, 3 / 2, by norm_num⟩ ⟨5 / 2, 7 / 2, by norm_num⟩ h₂ h₄ ↔
        ∃ y, ((counitSector hr hs tp hA C hu).toBimodule.right y).unop = g := fun g => by
    rw [← harcs]
    refine (C.mem_twoArcs_iff_exists_pairRep hA hl.separated_halved
      (A.normalMapHom _ (L.oriented.isPreserving_toHalved (-1)))
      (A.normalMapHom _ (L.oriented.reverse.isPreserving_toHalved 1)) (τ.iso L.oriented)
      (hA.surjective_map_toHalved _ _) (hA.surjective_map_toHalved _ _) (τ.bijective _) g).trans
      ⟨fun ⟨w, hw⟩ => ?_, fun ⟨y, hy⟩ => ⟨(BicolouredNet.identity T).map BiInterval.standard.flip y,
          hy⟩⟩
    obtain ⟨y, rfl⟩ := hflip w
    exact ⟨y, hw⟩
  refine SetLike.ext fun z => Bimodule.mem_rightCommutant.trans
    (Iff.trans ?_ mem_commutant_iff.symm)
  refine ⟨fun h g hg => ?_, fun h y => ?_⟩
  · obtain ⟨y, rfl⟩ := (hrange g).1 hg
    exact (h y).symm
  · exact (h _ ((hrange _).2 ⟨y, rfl⟩)).symm

end IsEvaluation

end Net

end ConformalNet
