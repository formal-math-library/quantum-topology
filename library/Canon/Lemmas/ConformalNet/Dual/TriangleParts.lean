/-
Fusion maps on the overlap of the two continuations.
-/
import Canon.ConformalNet.Dual
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.Dual.ScalarHorizontal
import Canon.Lemmas.ConformalNet.FusionFunctions

/-!
# The overlaps of the continuations

In a threefold fusion a continued part is continued again. Where a fusion over the trivial net is
a tensor product, its maps on a continued part are then known from the standard interval, and the
maps into a defect that identifies all intervals do not depend on the interval.

## Main results

* `ConformalNet.BicolouredNet.Fusion.tensor_left_leftPart`,
  `ConformalNet.BicolouredNet.Fusion.tensor_right_leftPart`: the two maps of a tensor product on a
  continued white part.
* `ConformalNet.BicolouredNet.Fusion.left_middle`, `ConformalNet.BicolouredNet.Fusion.right_middle`:
the maps
  into a defect that identifies all intervals, on the middle parts.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

attribute [local instance 2000] homFunCoe normalFunCoe

open BiInterval (standard)

namespace BicolouredNet

variable {A B C : Net}

namespace Fusion

section Tensor

variable {D : BicolouredNet A Net.trivial} {E : BicolouredNet Net.trivial B} {F : BicolouredNet A B}
  {tp : BicolouredNet.TensorProduct (TensorUnit.unitRight A) (TensorUnit.unitLeft B) D E F}

/-- An element over a shorter interval is known from its image in the standard one. -/
theorem eq_of_map_eq {K : BiInterval} (g : BiInterval.Emb K standard) {z : (F.alg K).Elements}
    {w : (spatialTensor (D.alg K).alg (E.alg K).alg).toStarSubalgebra}
    (h : ∀ u, tp.iso K u = w → tp.iso standard (F.map g z) = tp.iso standard (F.map g u)) :
    tp.iso K z = w := by
  obtain ⟨u, hu⟩ := (tp.iso_bijective K).surjective w
  exact (congrArg (fun z => tp.iso K z)
    (F.map_injective g ((tp.iso_bijective standard).injective (h u hu)))).trans hu

/-- The first map of a tensor product is the identity on a continued white part. -/
theorem tensor_left_leftPart (φ : Fusion D E F) (hD : D.IsDefect)
    (h : ∀ x, tp.iso standard (φ.left standard x) =
      leftFactor _ (D.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (I : BiInterval) (x : (D.alg I.leftPart).Elements) :
    tp.iso I.leftPart (φ.left I.leftPart x) = leftFactor _ x := by
  have hlo : max I.lo (-1) < 0 := max_lt I.lo_neg (by norm_num)
  let K : BiInterval :=
    ⟨⟨max I.lo (-1), 1 / 3, hlo.trans (by norm_num)⟩, hlo, by norm_num, I.positive⟩
  let f : BiInterval.Emb K I.leftPart := BiInterval.Emb.incl (le_max_left _ _) le_rfl
  let f' : BiInterval.Emb K.leftPart I.leftPart.leftPart :=
    BiInterval.Emb.incl (le_max_left _ _) le_rfl
  have hK : ∀ y, tp.iso K (φ.left K y) = leftFactor _ y := fun y => by
    let g : BiInterval.Emb K standard :=
      BiInterval.Emb.incl (le_max_right _ _) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    let g' : BiInterval.Emb K.leftPart standard.leftPart :=
      BiInterval.Emb.incl (le_max_right _ _) le_rfl
    refine eq_of_map_eq g fun u hu => ?_
    rw [← φ.left_map g g' (fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩), h,
      tp.map_first g hu, ← D.map_comp]
    exact congrArg (fun k => leftFactor _ (D.map k y)) (BiInterval.Emb.ext (funext fun u => rfl))
  have hm : max I.lo (-1) / 2 < 0 := by linarith
  have hlm : I.lo < max I.lo (-1) / 2 := by linarith [le_max_left I.lo (-1)]
  let g : BiInterval.WhiteEmb ((I.leftPart).toInterval.initial hlm) I.leftPart :=
    I.leftPart.initialWhite hlm hm
  have hgen := hD.additivity_white f g (by
    refine Set.Subset.antisymm (Set.union_subset ?_ ?_) fun u hu => ?_
    · rintro _ ⟨v, rfl⟩
      exact (f.toEmb v).2
    · rintro _ ⟨v, rfl⟩
      exact (g.toEmb v).2
    · rcases le_total u (max I.lo (-1) / 2) with h | h
      · exact Or.inr ⟨⟨u, hu.1, h⟩, rfl⟩
      · exact Or.inl ⟨⟨u, show max I.lo (-1) ≤ u by linarith, hu.2⟩, rfl⟩)
  exact homFun_eq_of_ranges hgen ((tp.iso I.leftPart).comp (φ.left I.leftPart))
    (leftFactorHom (D.alg I.leftPart).alg (E.alg I.leftPart).alg)
    (fun y => (congrArg (fun z => tp.iso _ z)
      (φ.left_map f f' (fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩) y)).trans
        (tp.map_first f (hK y)))
    (fun y => (congrArg (fun z => tp.iso _ z)
      (φ.left_map_white g g (fun _ => rfl) y)).trans (tp.white_first g rfl)) x

/-- The second map of a tensor product on a continued white part is any natural family that is
the inclusion on the standard interval. -/
theorem tensor_right_leftPart (φ : Fusion D E F)
    (h : ∀ x, tp.iso standard (φ.right standard x) =
      rightFactor _ (E.map (standard.rightPartIncl BiInterval.standard_lo_le_third) x))
    (κ : ∀ I, NormalStarAlgHom (E.alg I.rightPart).alg (E.alg I).alg)
    (hκn : ∀ {I J : BiInterval} (f : BiInterval.Emb I J)
      (f' : BiInterval.Emb I.rightPart J.rightPart), BiInterval.IsRightContinuation f f' →
        ∀ x, κ J (E.map f' x) = E.map f (κ I x))
    (hκ0 : ∀ x, κ standard x =
      E.map (standard.rightPartIncl BiInterval.standard_lo_le_third) x)
    (I : BiInterval) (x : (E.alg I.leftPart.rightPart).Elements) :
    tp.iso I.leftPart (φ.right I.leftPart x) = rightFactor _ (κ I.leftPart x) := by
  have hlo : max I.lo (-1) < 0 := max_lt I.lo_neg (by norm_num)
  let K : BiInterval :=
    ⟨⟨max I.lo (-1), 1 / 3, hlo.trans (by norm_num)⟩, hlo, by norm_num, I.positive⟩
  let f : BiInterval.Emb K I.leftPart := BiInterval.Emb.incl (le_max_left _ _) le_rfl
  have hf : BiInterval.IsRightContinuation f (BiInterval.Emb.id I.leftPart.rightPart) :=
    fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩
  have hid := E.map_id I.leftPart.rightPart x
  have hK : tp.iso K (φ.right K x) = rightFactor _ (κ K x) := by
    let g : BiInterval.Emb K standard :=
      BiInterval.Emb.incl (le_max_right _ _) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    let g' : BiInterval.Emb K.rightPart standard.rightPart :=
      BiInterval.Emb.incl le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    have hg : BiInterval.IsRightContinuation g g' :=
      fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩
    refine eq_of_map_eq g fun u hu => ?_
    exact ((congrArg (tp.iso standard) (φ.right_map g g' hg x)).symm.trans (h _)).trans
      ((congrArg (rightFactor _) ((hκ0 _).symm.trans (hκn g g' hg x))).trans
        (tp.map_second g hu).symm)
  refine ((congrArg (fun y => tp.iso I.leftPart (φ.right I.leftPart y)) hid).symm.trans
    (congrArg (tp.iso _) (φ.right_map f _ hf x))).trans
      ((tp.map_second f hK).trans (congrArg (rightFactor _) ?_))
  exact (hκn f _ hf x).symm.trans (congrArg (κ I.leftPart) hid)

end Tensor


variable {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
  {M : VonNeumannAlgCat.{0}} {θ : ∀ I, (F.alg I).Elements → M.Elements}

/-- The first map, on the part continued on both sides, read where it lands. -/
theorem left_middle (φ : Fusion D E F)
    (hθ : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, θ J (F.map f x) = θ I x)
    (κ : ∀ I, NormalStarAlgHom (D.alg I.rightPart).alg (D.alg I).alg)
    (hκn : ∀ {I J : BiInterval} (f : BiInterval.Emb I J)
      (f' : BiInterval.Emb I.rightPart J.rightPart), BiInterval.IsRightContinuation f f' →
        ∀ x, κ J (D.map f' x) = D.map f (κ I x))
    (hκ0 : ∀ x, κ BiInterval.standard x =
      D.map (BiInterval.Emb.incl (I := BiInterval.standard.rightPart) (J := BiInterval.standard)
        (by norm_num [BiInterval.standard, BiInterval.rightPart]) le_rfl) x)
    (I : BiInterval) (x : (D.alg I.leftPart.rightPart).Elements) :
    θ I (φ.left I (κ I.leftPart x)) = θ I.rightPart (φ.left I.rightPart x) := by
  have hlo : max I.lo (-(1 / 3)) < 0 := max_lt I.lo_neg (by norm_num)
  have hhi : 0 < min (1 / 3) I.hi := lt_min (by norm_num) I.hi_pos
  let K : BiInterval :=
    ⟨⟨max I.lo (-(1 / 3)), min (1 / 3) I.hi, hlo.trans hhi⟩, hlo, hhi, I.positive⟩
  let m : BiInterval.Emb K.leftPart I.rightPart.leftPart :=
    BiInterval.Emb.incl (le_max_right _ _) le_rfl
  have hid : ∀ y, κ I.rightPart.leftPart y = y := fun y => by
    let g : BiInterval.Emb I.rightPart.leftPart BiInterval.standard :=
      BiInterval.Emb.incl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num)
        (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    let g' : BiInterval.Emb I.rightPart.leftPart.rightPart BiInterval.standard.rightPart :=
      BiInterval.Emb.incl le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    refine D.map_injective g ?_
    rw [← hκn g g' (fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩), hκ0, ← D.map_comp]
    exact congrArg (fun k => D.map k y) (BiInterval.Emb.ext (funext fun u => rfl))
  have hx : D.map m (κ K.leftPart x) = x :=
    ((hκn m (BiInterval.Emb.id _) (fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩) x).symm.trans
      (congrArg (κ _) (D.map_id _ x))).trans (hid x)
  let a : BiInterval.Emb K.leftPart I.leftPart := BiInterval.Emb.incl (le_max_left _ _) le_rfl
  have hI : κ I.leftPart x = D.map a (κ K.leftPart x) :=
    (congrArg (κ _) (D.map_id _ x).symm).trans
      (hκn a (BiInterval.Emb.id _) (fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩) x)
  rw [hI, φ.left_map
      (BiInterval.Emb.incl (I := K) (J := I) (le_max_left _ _) (min_le_right _ _)) a
      (fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩), hθ]
  conv_rhs => rw [← hx]
  rw [φ.left_map
      (BiInterval.Emb.incl (I := K) (J := I.rightPart) (le_max_right _ _) (min_le_right _ _)) m
      (fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩), hθ]

/-- The second map does not see the white part outside the continuation. -/
theorem right_middle (φ : Fusion D E F)
    (hθ : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, θ J (F.map f x) = θ I x)
    (I : BiInterval) (x : (E.alg I.rightPart).Elements) :
    θ I (φ.right I x) = θ I.rightPart (φ.right I.rightPart x) := by
  have hlo : max I.lo (-(1 / 3)) < 0 := max_lt I.lo_neg (by norm_num)
  let K : BiInterval :=
    ⟨⟨max I.lo (-(1 / 3)), I.hi, hlo.trans I.hi_pos⟩, hlo, I.hi_pos, I.positive⟩
  have h : ∀ (J : BiInterval) (f : BiInterval.Emb K J)
      (f' : BiInterval.Emb K.rightPart J.rightPart) (y : (E.alg K.rightPart).Elements),
      BiInterval.IsRightContinuation f f' →
        θ J (φ.right J (E.map f' y)) = θ K (φ.right K y) := fun J f f' y hf => by
    rw [φ.right_map f f' hf, hθ]
  have h₁ := h I (BiInterval.Emb.incl (le_max_left _ _) le_rfl) (BiInterval.Emb.id _) x
    (fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩)
  have h₂ := h I.rightPart (BiInterval.Emb.incl (le_max_right _ _) le_rfl) (BiInterval.Emb.id _) x
    (fun x' => ⟨fun _ => rfl, fun u hu _ => hu.symm⟩)
  have hid := E.map_id K.rightPart x
  exact (congrArg (fun y => θ I (φ.right I y)) hid).symm.trans (h₁.trans
    (h₂.symm.trans (congrArg (fun y => θ I.rightPart (φ.right I.rightPart y)) hid)))

end Fusion

end BicolouredNet

end ConformalNet
