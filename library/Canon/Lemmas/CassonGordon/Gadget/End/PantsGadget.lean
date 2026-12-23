/-
The compactness and the monodromy of the end of the pants gadget.
-/
import Canon.Lemmas.CassonGordon.Gadget.End.Loops
import Canon.Lemmas.CassonGordon.Gadget.End.Pants

/-!
# The end of the pants gadget, as a covering of the pretzel cover

Off balls round the origins of the legs what is below a height of the end is compact, so the
section of the end is a compact manifold covering the glued space regularly.  Along the loop round
the centre of the `i`-th disc the monodromy is the value of the character of the leg at one, along
the fibre it is trivial.

## Main results

* `CassonGordon.PantsCentre.isCompact_rest`, `CassonGordon.PantsCentre.compactSpace_section`.
* `CassonGordon.PantsCentre.monodromy_centreLoop`, `CassonGordon.PantsCentre.monodromy_fibreLoop`.
-/

open Set Function Topology Manifold
open Knot.CassonGordon.SquareSurface Knot.PretzelCover
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

namespace PantsCentre

variable {n : ℕ} [NeZero n] {a b : ℤ} {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p : Fin 3 → ℤ}
  {k : ℂ → ℂ × ℝ} (hk : IsPantsSphere σ k) (A : ∀ i, PantsArm n a b (endOf i)) (ε : Fin 3 → ℤˣ)
  (hweight : ∀ i, (A i).weight = (ε i : ℤ)) (hp : ∀ i, p i = -(ε i : ℤ) * (A i).order)
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [MulAction (rootsOfUnity n ℂ) W]
  [ContinuousConstSMul (rootsOfUnity n ℂ) W] [Nonempty W] [Nonempty (space σ p)]
  (Γ : Gadget (centre A) W)

/-- The balls of radius `δ` round the origins of the legs. -/
def tips (δ : ℝ) (i : Fin 3) : Set (A i).leg.Plane :=
  {v | ‖(v : EuclideanSpace ℝ (Fin 4))‖ < δ}

omit [NeZero n] in
/-- The tips are open. -/
theorem isOpen_tips (δ : ℝ) (i : Fin 3) : IsOpen (tips A δ i) :=
  isOpen_lt continuous_subtype_val.norm continuous_const

include hσ hσ1 hk hweight hp

omit [T2Space W] in
/-- **What is below a height is compact**, off small tips. -/
theorem isCompact_rest (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    IsCompact ((endMaps hσ hσ1 hk A ε hweight hp).endEmbedding Γ '' (univ ×ˢ Ioi t) ∪
      ⋃ i, ⋃ g : rootsOfUnity n ℂ,
        (fun v => Γ.leg i (inducedClass (A i).leg.char g v)) '' tips A δ i)ᶜ := by
  obtain ⟨K₀, hK₀, K₁, hK₁, hC, hL⟩ := exists_compact_cover A t hδ hδ1
  refine (endMaps hσ hσ1 hk A ε hweight hp).isCompact_rest Γ t (tips A δ) (isOpen_tips A δ) K₀ hK₀
    K₁ hK₁ (fun z => ?_) hL
  rcases hC z with h | h | ⟨i, g, v, hv, e, hK⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨i, g, v, hv, e, Or.inl hK⟩)

omit [T2Space W] in
/-- **The section is compact.** -/
theorem compactSpace_section :
    CompactSpace ((endMaps hσ hσ1 hk A ε hweight hp).Section Γ) :=
  (endMaps hσ hσ1 hk A ε hweight hp).compactSpace_section Γ (tips A 1)
    (fun _ v (hv : ‖(v : EuclideanSpace ℝ (Fin 4))‖ < 1) hmem => by
      have h1 : (1 : ℝ) < ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ := hmem
      linarith [Leg.norm_snd_le (v : EuclideanSpace ℝ (Fin 4))])
    (isCompact_rest hσ hσ1 hk A ε hweight hp Γ 0 one_pos le_rfl)

/-- **The monodromy round a centre** is the value of the character at one. -/
theorem monodromy_centreLoop (i : Fin 3)
    (lift : C(unitInterval, (endMaps hσ hσ1 hk A ε hweight hp).Section Γ))
    (hlift : ∀ r : unitInterval, (endMaps hσ hσ1 hk A ε hweight hp).sectionProj Γ (lift r) =
      centreLoop hσ hσ1 p i (Circle.exp (2 * Real.pi * r))) :
    lift 1 = (A i).leg.char (Multiplicative.ofAdd 1) • lift 0 := by
  have := compactSpace_section hσ hσ1 hk A ε hweight hp Γ
  have h := (endMaps hσ hσ1 hk A ε hweight hp).monodromy_centreLoop hσ hσ1 Γ i zero_le_one
    (c := (ε i : ℤ)) (εa := -ε i) (εb := ε i) (weight_mul_self A ε hweight i) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) lift hlift
  rwa [← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one] at h

/-- **The monodromy along the fibre** is trivial. -/
theorem monodromy_fibreLoop
    (lift : C(unitInterval, (endMaps hσ hσ1 hk A ε hweight hp).Section Γ))
    (hlift : ∀ r : unitInterval, (endMaps hσ hσ1 hk A ε hweight hp).sectionProj Γ (lift r) =
      fibreLoop hσ hσ1 p (Circle.exp (2 * Real.pi * r))) :
    lift 1 = lift 0 := by
  have := compactSpace_section hσ hσ1 hk A ε hweight hp Γ
  let D := endMaps hσ hσ1 hk A ε hweight hp
  have hpole : ((0, 1) : ℂ × ℝ) ∈ sphereTwo := by simp [sphereTwo]
  have hrad : ∀ j, discRadius σ j ((0, 1) : ℂ × ℝ) = 1 := fun j =>
    discRadius_eq_one_of_fst_eq_zero hσ hσ1 hpole rfl
  obtain ⟨x₀, hx₀, hk₀⟩ := hk.image_eq.symm.subset
    (⟨hpole, fun j => by rw [hrad j]; exact one_ne_zero⟩ :
      ((0, 1) : ℂ × ℝ) ∈ {q | q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0})
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (pantsFunction a b x₀) (NeZero.pos n)
  let z : ℝ → PantsCentre n a b := fun r =>
    mk x₀ (((2 : ℝ) : ℂ) * Circle.exp (2 * Real.pi * r)) y hx₀.1 hx₀.2 hy
  have hz : ∀ r, z r ∈ endSet := fun r => by
    show 1 < ‖(z r).fibre‖
    simp only [z, fibre_mk, norm_mul, Complex.norm_real, Circle.norm_coe]
    norm_num
  have hzc : Continuous z :=
    (((pairEquiv.continuous.comp (continuous_const.prodMk (continuous_const.mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_id)))))).prodMk continuous_const).subtype_mk _)
  have hhgt : ∀ r, endHeight (z r) = 0 := fun r => by
    show Real.log (‖(z r).fibre‖ - 1) = 0
    simp only [z, fibre_mk, norm_mul, Complex.norm_real, Circle.norm_coe]
    norm_num
  have hprj : ∀ r, endProjection hσ hσ1 hk p (z r) =
      fibreLoop hσ hσ1 p (Circle.exp (2 * Real.pi * r)) := fun r => by
    refine Subtype.ext (Eq.trans ?_ (coe_fibreLoop hσ hσ1 _).symm)
    refine congrArg (outerEmb σ p) (Prod.ext (Subtype.ext ?_) (Circle.ext ?_))
    · show squeeze σ (k (z r).x) = ((0, 1) : ℂ × ℝ)
      rw [show (z r).x = x₀ from x_mk .., hk₀]
      exact squeeze_of_forall fun j => (hrad j).ge
    · show (axisUnit (z r).fibre : ℂ) = _
      rw [show (z r).fibre = ((2 : ℝ) : ℂ) * Circle.exp (2 * Real.pi * r) from fibre_mk ..,
        axisUnit_real_mul two_pos, coe_axisUnit (Circle.coe_ne_zero _), Circle.norm_coe,
        Complex.ofReal_one, div_one]
  have hper : z 1 = z 0 := by
    simp only [z, mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero]
  let P : C(unitInterval, W) := ⟨fun r => Γ.centre (z r),
    Γ.isOpenEmbedding_centre.continuous.comp (hzc.comp continuous_subtype_val)⟩
  let γ : C(unitInterval, space σ p) :=
    ⟨fun r => fibreLoop hσ hσ1 p (Circle.exp (2 * Real.pi * r)),
      (fibreLoop hσ hσ1 p).continuous.comp (Circle.exp.continuous.comp (by fun_prop))⟩
  have hP : ∀ r : unitInterval, ∃ line, D.IsOver Γ (P r) (0, γ r, line) := fun r =>
    ⟨(D.centreValue Γ (z r)).2.2, Or.inl ⟨z r, hz r, rfl,
      Prod.ext (hhgt r) (Prod.ext (hprj r) rfl)⟩⟩
  have hend : P 1 = (1 : rootsOfUnity n ℂ) • P 0 :=
    (congrArg Γ.centre hper).trans (one_smul _ _).symm
  exact (D.sectionProj_monodromy Γ hP hend lift hlift).trans (one_smul _ _)

end PantsCentre

end CassonGordon

end
