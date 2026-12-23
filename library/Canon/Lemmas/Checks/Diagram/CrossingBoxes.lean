/-
Boxes about the crossings of a plane diagram, and the arcs of the diagram between them.
-/
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Lemmas.Jordan.Arc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Boxes about the crossings of a plane diagram

The crossings of a plane diagram are put into disjoint boxes: about every crossing lies the image
of a square, in which the diagram consists of the two axes, the overcrossing being the horizontal
one.  Outside the boxes the diagram consists of the components without crossings and of one arc for
every edge of its code.

## Main definitions and results

They lie in the namespace `Checks.PlaneStates`.

* `IsBoxSystem`: disjoint boxes about points of the plane, with the diagram on their axes.
* `exists_arcs`: the arcs between the boxes join the ends of the half axes as the edges of the code
  join the darts.
-/

open Set Filter Topology Diagram

noncomputable section

namespace Checks.PlaneStates

/-- The ends of the two axes of the square `[-1, 1]²`, counterclockwise. -/
def axisEnd : ZMod 4 → ℝ × ℝ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- A point on the axes of the square is a multiple of an end of them. -/
private theorem exists_axisEnd {p : ℝ × ℝ} (h : p.1 = 0 ∨ p.2 = 0) (h0 : p ≠ 0) :
    ∃ j, p = ‖p‖ • axisEnd j := by
  obtain ⟨x, y⟩ := p
  rcases h with rfl | rfl
  · rcases lt_or_gt_of_ne (show y ≠ 0 from fun h => h0 (by rw [h]; rfl)) with hy | hy
    · exact ⟨3, by simp [axisEnd, Prod.norm_def, abs_of_neg hy, hy.le]⟩
    · exact ⟨1, by simp [axisEnd, Prod.norm_def, abs_of_pos hy, hy.le]⟩
  · rcases lt_or_gt_of_ne (show x ≠ 0 from fun h => h0 (by rw [h]; rfl)) with hx | hx
    · exact ⟨2, by simp [axisEnd, Prod.norm_def, abs_of_neg hx, hx.le]⟩
    · exact ⟨0, by simp [axisEnd, Prod.norm_def, abs_of_pos hx, hx.le]⟩

/-- The ends of the axes have norm one. -/
private theorem norm_axisEnd (j : ZMod 4) : ‖axisEnd j‖ = 1 := by
  fin_cases j <;> simp [axisEnd, Prod.norm_def]

/-- The next end counterclockwise is the one that makes a positive pair. -/
private theorem det_axisEnd (j l : ZMod 4) :
    0 < (axisEnd j).1 * (axisEnd l).2 - (axisEnd j).2 * (axisEnd l).1 ↔ l = j + 1 := by
  let a : ZMod 4 → ℤ := ![1, 0, -1, 0]
  let b : ZMod 4 → ℤ := ![0, 1, 0, -1]
  have h1 : ∀ j, axisEnd j = ((a j : ℝ), (b j : ℝ)) := fun j => by
    fin_cases j <;> simp [axisEnd, a, b]
  have key : ∀ j l : ZMod 4, 0 < a j * b l - b j * a l ↔ l = j + 1 := by decide
  rw [h1, h1, ← key]
  change (0 : ℝ) < (a j : ℝ) * b l - b j * a l ↔ _
  norm_cast

/-- The ends of the horizontal axis. -/
private theorem axisEnd_snd_eq_zero_iff (j : ZMod 4) : (axisEnd j).2 = 0 ↔ j = 0 ∨ j = 2 := by
  rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
  · exact iff_of_true rfl (by decide)
  · exact iff_of_false (by simp [axisEnd]) (by decide)
  · exact iff_of_true rfl (by decide)
  · exact iff_of_false (by simp [axisEnd]) (by decide)

/-- Of two neighbouring ends one lies on each axis. -/
private theorem exists_eq_axisEnd {l m : ZMod 4} (h : m = l + 1 ∨ m = l - 1) :
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ (axisEnd l = (a, 0) ∧ axisEnd m = (0, b) ∨
      axisEnd l = (0, b) ∧ axisEnd m = (a, 0)) := by
  have h0 : (-1 : ℝ) ≠ 0 := by norm_num
  rcases (by decide : ∀ l m : ZMod 4, m = l + 1 ∨ m = l - 1 → l = 0 ∧ m = 1 ∨ l = 0 ∧ m = 3 ∨
    l = 2 ∧ m = 1 ∨ l = 2 ∧ m = 3 ∨ m = 0 ∧ l = 1 ∨ m = 0 ∧ l = 3 ∨ m = 2 ∧ l = 1 ∨
    m = 2 ∧ l = 3) l m h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, 1, one_ne_zero, one_ne_zero, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨1, -1, one_ne_zero, h0, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨-1, 1, h0, one_ne_zero, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨-1, -1, h0, h0, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨1, 1, one_ne_zero, one_ne_zero, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨1, -1, one_ne_zero, h0, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨-1, 1, h0, one_ne_zero, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨-1, -1, h0, h0, Or.inr ⟨rfl, rfl⟩⟩

/-- The ends of the axes lie in the square. -/
theorem axisEnd_mem (j : ZMod 4) : axisEnd j ∈ Icc (-1 : ℝ × ℝ) 1 := by
  fin_cases j <;> constructor <;> constructor <;> simp [axisEnd]

/-- The square is convex. -/
theorem convex_square : Convex ℝ (Icc (-1 : ℝ × ℝ) 1) := by
  rw [show Icc (-1 : ℝ × ℝ) 1 = Icc (-1) 1 ×ˢ Icc (-1) 1 from Icc_prod_eq _ _]
  exact (convex_Icc _ _).prod (convex_Icc _ _)

/-- The other end of an axis. -/
theorem axisEnd_add_two (j : ZMod 4) : axisEnd (j + 2) = -axisEnd j := by
  rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
  · change ((-1 : ℝ), (0 : ℝ)) = -(1, 0); simp
  · change ((0 : ℝ), (-1 : ℝ)) = -(0, 1); simp
  · change ((1 : ℝ), (0 : ℝ)) = -(-1, 0); simp
  · change ((0 : ℝ), (1 : ℝ)) = -(0, -1); simp

/-- The four ends of the axes are different. -/
theorem axisEnd_injective : Function.Injective axisEnd := by
  have h1 : ∀ j, axisEnd j ≠ 0 := fun j h => by
    have h1 := axisEnd_mem j
    obtain ⟨a, b, ha, hb, ⟨h2, -⟩ | ⟨h2, -⟩⟩ := exists_eq_axisEnd (l := j) (Or.inl rfl)
    · exact ha (congrArg Prod.fst (h2.symm.trans h))
    · exact hb (congrArg Prod.snd (h2.symm.trans h))
  intro j l h
  rcases (by decide : ∀ j l : ZMod 4, j = l ∨ (l = j + 1 ∨ l = j - 1) ∨ l = j + 2) j l with
    h2 | h2 | rfl
  · exact h2
  · obtain ⟨a, b, ha, hb, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := exists_eq_axisEnd h2
    · exact absurd (congrArg Prod.fst (h3.symm.trans (h.trans h4))) ha
    · exact absurd (congrArg Prod.fst (h3.symm.trans (h.trans h4))).symm ha
  · rw [axisEnd_add_two] at h
    exact absurd (self_eq_neg.1 h) (h1 j)

/-- The segment between two neighbouring ends meets the axes in its end points only. -/
theorem eq_zero_or_eq_one_of_lineMap {l m : ZMod 4} (h : m = l + 1 ∨ m = l - 1) {x : ℝ}
    (hx : (AffineMap.lineMap (axisEnd l) (axisEnd m) x : ℝ × ℝ).1 = 0 ∨
      (AffineMap.lineMap (axisEnd l) (axisEnd m) x : ℝ × ℝ).2 = 0) : x = 0 ∨ x = 1 := by
  obtain ⟨a, b, ha, hb, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := exists_eq_axisEnd h
  all_goals
    simp only [h3, h4, AffineMap.lineMap_apply_module, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      mul_zero, zero_add, add_zero, mul_eq_zero, ha, hb, or_false, sub_eq_zero] at hx
    tauto

/-- The segments between two neighbouring ends and between the opposite ones do not meet. -/
theorem lineMap_ne_lineMap_add_two {l m : ZMod 4} (h : m = l + 1 ∨ m = l - 1) (x y : ℝ) :
    (AffineMap.lineMap (axisEnd l) (axisEnd m) x : ℝ × ℝ) ≠
      AffineMap.lineMap (axisEnd (l + 2)) (axisEnd (m + 2)) y := by
  intro he
  rw [axisEnd_add_two, axisEnd_add_two] at he
  obtain ⟨a, b, ha, hb, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := exists_eq_axisEnd h
  all_goals
    simp only [h3, h4, AffineMap.lineMap_apply_module, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      mul_zero, zero_add, add_zero, Prod.neg_mk, neg_zero, Prod.mk.injEq] at he
  · have e1 : a * (2 - x - y) = 0 := by linear_combination he.1
    have e2 : b * (x + y) = 0 := by linear_combination he.2
    have e3 := (mul_eq_zero.1 e1).resolve_left ha
    have e4 := (mul_eq_zero.1 e2).resolve_left hb
    linarith
  · have e1 : a * (x + y) = 0 := by linear_combination he.1
    have e2 : b * (2 - x - y) = 0 := by linear_combination he.2
    have e3 := (mul_eq_zero.1 e1).resolve_left ha
    have e4 := (mul_eq_zero.1 e2).resolve_left hb
    linarith

variable {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The derivative of a map of the plane is invertible where its determinant is positive. -/
private theorem exists_hasStrictFDerivAt (hφ : ContDiff ℝ 1 φ) {p : ℝ × ℝ}
    (hp : 0 < planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1))) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2), HasStrictFDerivAt φ (L : ℝ × ℝ →L[ℝ] _) p ∧
      ∀ v, L v = fderiv ℝ φ p v := by
  have hinj : Function.Injective (fderiv ℝ φ p : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    have h1 : a • fderiv ℝ φ p (1, 0) + b • fderiv ℝ φ p (0, 1) = 0 := by
      rw [← map_smul, ← map_smul, ← map_add]
      simpa using hab
    have h2 : ∀ i, a * fderiv ℝ φ p (1, 0) i + b * fderiv ℝ φ p (0, 1) i = 0 := fun i =>
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) h1
    unfold planeDet at hp
    refine Prod.ext ?_ ?_
    · refine (mul_eq_zero.1 (?_ : a * (fderiv ℝ φ p (1, 0) 0 * fderiv ℝ φ p (0, 1) 1 -
        fderiv ℝ φ p (1, 0) 1 * fderiv ℝ φ p (0, 1) 0) = 0)).resolve_right hp.ne'
      linear_combination fderiv ℝ φ p (0, 1) 1 * h2 0 - fderiv ℝ φ p (0, 1) 0 * h2 1
    · refine (mul_eq_zero.1 (?_ : b * (fderiv ℝ φ p (1, 0) 0 * fderiv ℝ φ p (0, 1) 1 -
        fderiv ℝ φ p (1, 0) 1 * fderiv ℝ φ p (0, 1) 0) = 0)).resolve_right hp.ne'
      linear_combination fderiv ℝ φ p (1, 0) 0 * h2 1 - fderiv ℝ φ p (1, 0) 1 * h2 0
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hinj (by simp)).toContinuousLinearEquiv, ?_,
    fun v => rfl⟩
  exact hφ.contDiffAt.hasStrictFDerivAt (by simp)

/-- **The exit from a box.** A curve that starts at the centre of a box and runs on its axes while
it is in the box leaves it along one half axis. -/
private theorem exists_exit (hφ : ContDiff ℝ 1 φ) (hinj : InjOn φ (Icc (-1) 1))
    (hpos : ∀ p ∈ Icc (-1 : ℝ × ℝ) 1, 0 < planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1)))
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} (hg : Continuous g) {ℓ : ℝ} (hℓ : 0 < ℓ) (h0 : g 0 = φ 0)
    (hgi : InjOn g (Ioo 0 ℓ)) (hne : ∀ θ ∈ Ioo 0 ℓ, g θ ≠ φ 0)
    (hend : g ℓ ∈ φ '' Icc (-1) 1 → g ℓ = φ 0)
    (haxes : ∀ p ∈ Icc (-1 : ℝ × ℝ) 1, φ p ∈ range g → p.1 = 0 ∨ p.2 = 0)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : HasDerivAt g w 0) (hw0 : w ≠ 0) :
    ∃ j, ∃ a ∈ Ioo 0 ℓ, g a = φ (axisEnd j) ∧
      (∀ θ ∈ Icc 0 a, ∃ r ∈ Icc (0 : ℝ) 1, g θ = φ (r • axisEnd j)) ∧
      (∀ r ∈ Ioc (0 : ℝ) 1, ∃ θ ∈ Ioc 0 a, g θ = φ (r • axisEnd j)) ∧
      ∃ ρ > (0 : ℝ), w = ρ • fderiv ℝ φ 0 (axisEnd j) := by
  have hQ : IsCompact (Icc (-1 : ℝ × ℝ) 1) := isCompact_Icc
  have hint : interior (Icc (-1 : ℝ × ℝ) 1) = Ioo (-1) 1 ×ˢ Ioo (-1) 1 := by
    rw [show Icc (-1 : ℝ × ℝ) 1 = Icc (-1) 1 ×ˢ Icc (-1) 1 from (Icc_prod_eq _ _), interior_prod_eq,
      interior_Icc]
  have h0Q : (0 : ℝ × ℝ) ∈ interior (Icc (-1 : ℝ × ℝ) 1) := by rw [hint]; norm_num
  set B := φ '' Icc (-1) 1 with hB
  have hBc : IsClosed B := (hQ.image hφ.continuous).isClosed
  have hopen : ∀ p ∈ interior (Icc (-1 : ℝ × ℝ) 1), φ p ∈ interior B := by
    intro p hp
    obtain ⟨L, hL, -⟩ := exists_hasStrictFDerivAt hφ (hpos p (interior_subset hp))
    rw [mem_interior_iff_mem_nhds, ← hL.map_nhds_eq_of_equiv]
    exact image_mem_map (mem_interior_iff_mem_nhds.1 hp)
  -- The curve stays in the box up to the parameter `T`.
  obtain ⟨T, hT, hTB, hTe⟩ : ∃ T ∈ Icc 0 ℓ, (∀ θ ∈ Icc 0 T, g θ ∈ B) ∧
      (T = ℓ ∨ g T ∉ interior B) := by
    by_cases hN : ∀ θ ∈ Icc 0 ℓ, g θ ∈ B
    · exact ⟨ℓ, ⟨hℓ.le, le_rfl⟩, hN, Or.inl rfl⟩
    push Not at hN
    set N := {θ | θ ∈ Icc 0 ℓ ∧ g θ ∉ B} with hNdef
    have hNne : N.Nonempty := hN
    have hNb : BddBelow N := ⟨0, fun θ hθ => hθ.1.1⟩
    have hTe : g (sInf N) ∉ interior B := fun h => by
      obtain ⟨θ, hθ, hθN⟩ := mem_closure_iff.1 (csInf_mem_closure hNne hNb) _
        (isOpen_interior.preimage hg) h
      exact hθN.2 (interior_subset hθ)
    have hT0 : 0 ≤ sInf N := le_csInf hNne fun θ hθ => hθ.1.1
    have hTℓ : sInf N ≤ ℓ := hNne.elim fun θ hθ => (csInf_le hNb hθ).trans hθ.1.2
    have hpos : 0 < sInf N := hT0.lt_of_ne fun h => hTe (by rw [← h, h0]; exact hopen 0 h0Q)
    refine ⟨sInf N, ⟨hT0, hTℓ⟩, fun θ hθ => ?_, Or.inr hTe⟩
    refine closure_minimal (s := Ico 0 (sInf N)) (fun t ht => ?_) (hBc.preimage hg)
      (by rwa [closure_Ico hpos.ne])
    by_contra h
    exact (csInf_le hNb ⟨⟨ht.1, ht.2.le.trans hTℓ⟩, h⟩).not_gt ht.2
  set ψ := Function.invFunOn φ (Icc (-1) 1) with hψ
  have hψc : ContinuousOn ψ B := Jordan.continuousOn_invFunOn hQ hφ.continuous.continuousOn hinj
  have hψl : ∀ p ∈ Icc (-1 : ℝ × ℝ) 1, ψ (φ p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
  have hψm : ∀ x ∈ B, ψ x ∈ Icc (-1 : ℝ × ℝ) 1 ∧ φ (ψ x) = x := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hψl p hp]
    exact ⟨hp, rfl⟩
  set f := ψ ∘ g with hf
  have hfc : ContinuousOn f (Icc 0 T) := hψc.comp hg.continuousOn hTB
  have hf0 : f 0 = 0 := by rw [hf, Function.comp, h0, hψl _ (interior_subset h0Q)]
  have hfg : ∀ θ ∈ Icc 0 T, φ (f θ) = g θ := fun θ hθ => (hψm _ (hTB θ hθ)).2
  have hfQ : ∀ θ ∈ Icc 0 T, f θ ∈ Icc (-1 : ℝ × ℝ) 1 := fun θ hθ => (hψm _ (hTB θ hθ)).1
  have hT0 : 0 < T := hT.1.lt_of_ne fun h => by
    subst h
    exact hTe.elim hℓ.ne fun h => h (h0 ▸ hopen 0 h0Q)
  have hfne : ∀ θ ∈ Ioo 0 ℓ, θ ≤ T → f θ ≠ 0 := fun θ hθ hθT h =>
    hne θ hθ (by rw [← hfg θ ⟨hθ.1.le, hθT⟩, h])
  -- Up to then it runs on one half axis.
  obtain ⟨j, hj⟩ : ∃ j, ∀ θ ∈ Ioo 0 ℓ, θ ≤ T → f θ = ‖f θ‖ • axisEnd j := by
    have hW : IsPreconnected (Ioo 0 ℓ ∩ Iic T) :=
      (ordConnected_Ioo.inter ordConnected_Iic).isPreconnected
    have hm : MapsTo (fun θ => ‖f θ‖⁻¹ • f θ) (Ioo 0 ℓ ∩ Iic T) (range axisEnd) := by
      rintro θ ⟨hθ, hθT⟩
      have h1 := hfne θ hθ hθT
      obtain ⟨j, hj⟩ := exists_axisEnd (haxes _ (hfQ θ ⟨hθ.1.le, hθT⟩)
        ⟨θ, (hfg θ ⟨hθ.1.le, hθT⟩).symm⟩) h1
      refine ⟨j, ?_⟩
      show _ = ‖f θ‖⁻¹ • f θ
      rw [hj, norm_smul, norm_axisEnd, norm_norm, mul_one, smul_smul,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h1), one_smul]
    have hc : ContinuousOn (fun θ => ‖f θ‖⁻¹ • f θ) (Ioo 0 ℓ ∩ Iic T) := by
      have h1 : ContinuousOn f (Ioo 0 ℓ ∩ Iic T) := hfc.mono fun θ hθ => ⟨hθ.1.1.le, hθ.2⟩
      exact (h1.norm.inv₀ fun θ hθ => norm_ne_zero_iff.2 (hfne θ hθ.1 hθ.2)).smul h1
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hW.eqOn_const_of_mapsTo (finite_range axisEnd).isDiscrete hc hm
      (range_nonempty _)
    refine ⟨j, fun θ hθ hθT => ?_⟩
    have h1 : ‖f θ‖⁻¹ • f θ = axisEnd j := hj ⟨hθ, hθT⟩
    rw [← h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hfne θ hθ hθT)), one_smul]
  have hrc : ContinuousOn (fun θ => ‖f θ‖) (Icc 0 T) := hfc.norm
  have hTlt : T < ℓ := by
    refine hT.2.lt_of_ne fun h => ?_
    subst h
    have hfT : f T = 0 := by
      rw [hf, Function.comp, hend (hTB T ⟨hT.1, le_rfl⟩), hψl _ (interior_subset h0Q)]
    have hm : 0 < ‖f (T / 2)‖ := norm_pos_iff.2 (hfne _ ⟨by linarith, by linarith⟩ (by linarith))
    have hmem : ‖f (T / 2)‖ / 2 ∈ Icc ‖f 0‖ ‖f (T / 2)‖ := by
      rw [hf0, norm_zero]; constructor <;> linarith
    have hmem' : ‖f (T / 2)‖ / 2 ∈ Icc ‖f T‖ ‖f (T / 2)‖ := by
      rw [hfT, norm_zero]; constructor <;> linarith
    obtain ⟨a, ha, ha'⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ T / 2)
      (hrc.mono (Icc_subset_Icc_right (by linarith))) hmem
    obtain ⟨b, hb, hb'⟩ := intermediate_value_Icc' (by linarith : T / 2 ≤ T)
      (hrc.mono (Icc_subset_Icc_left (by linarith))) hmem'
    simp only at ha' hb'
    have ha0 : a ≠ 0 := fun h => by rw [h, hf0, norm_zero] at ha'; linarith
    have hbT : b ≠ T := fun h => by rw [h, hfT, norm_zero] at hb'; linarith
    have haI : a ∈ Ioo 0 T := ⟨ha.1.lt_of_ne ha0.symm, by linarith [ha.2]⟩
    have hbI : b ∈ Ioo 0 T := ⟨by linarith [hb.1], hb.2.lt_of_ne hbT⟩
    have hab : a = b := hgi haI hbI (by
      rw [← hfg a ⟨haI.1.le, haI.2.le⟩, ← hfg b ⟨hbI.1.le, hbI.2.le⟩, hj a haI haI.2.le,
        hj b hbI hbI.2.le, ha', hb'])
    have : a = T / 2 := le_antisymm ha.2 (hab ▸ hb.1)
    rw [this] at ha'
    linarith
  have hle : ∀ θ ∈ Icc 0 T, ‖f θ‖ ≤ 1 := fun θ hθ => by
    have h1 := hfQ θ hθ
    exact max_le (abs_le.2 ⟨h1.1.1, h1.2.1⟩) (abs_le.2 ⟨h1.1.2, h1.2.2⟩)
  have hmul : ∀ θ ∈ Icc 0 T, f θ = ‖f θ‖ • axisEnd j := fun θ hθ => by
    rcases hθ.1.eq_or_lt with rfl | h
    · rw [hf0, norm_zero, zero_smul]
    · exact hj θ ⟨h, hθ.2.trans_lt hTlt⟩ hθ.2
  have hfT : ‖f T‖ = 1 := by
    refine (hle T ⟨hT.1, le_rfl⟩).eq_or_lt.resolve_right fun h => ?_
    refine hTe.elim hTlt.ne fun h' => h' ?_
    rw [← hfg T ⟨hT.1, le_rfl⟩]
    refine hopen _ ?_
    have h1 := (max_lt_iff.1 h).1
    have h2 := (max_lt_iff.1 h).2
    rw [hint]
    exact ⟨abs_lt.1 h1, abs_lt.1 h2⟩
  refine ⟨j, T, ⟨hT0, hTlt⟩, ?_, fun θ hθ => ⟨‖f θ‖, ⟨norm_nonneg _, hle θ hθ⟩, ?_⟩,
    fun r hr => ?_, ?_⟩
  · have := hmul T ⟨hT.1, le_rfl⟩
    rw [hfT, one_smul] at this
    rw [← this, hfg T ⟨hT.1, le_rfl⟩]
  · rw [← hmul θ hθ, hfg θ hθ]
  · obtain ⟨θ, hθ, hθr⟩ := intermediate_value_Icc hT.1 hrc (show r ∈ Icc ‖f 0‖ ‖f T‖ by
      rw [hf0, norm_zero, hfT]; exact ⟨hr.1.le, hr.2⟩)
    simp only at hθr
    refine ⟨θ, ⟨hθ.1.lt_of_ne fun h => ?_, hθ.2⟩, by rw [← hθr, ← hmul θ hθ, hfg θ hθ]⟩
    rw [← h, hf0, norm_zero] at hθr
    exact hr.1.ne hθr
  · obtain ⟨L, hL, hLv⟩ := exists_hasStrictFDerivAt hφ (hpos 0 (interior_subset h0Q))
    have hψ' : HasStrictFDerivAt ψ (L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) (φ 0) :=
      hL.to_local_left_inverse (by
        filter_upwards [mem_interior_iff_mem_nhds.1 h0Q] with p hp using hψl p hp)
    have hf' : HasDerivAt f (L.symm w) 0 := by
      rw [← h0] at hψ'
      exact hψ'.hasFDerivAt.comp_hasDerivAt 0 hw
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1
      (hf'.hasDerivWithinAt (s := Ioi 0))
    have hs' : Tendsto (fun θ => ‖slope f 0 θ‖ • axisEnd j) (𝓝[>] 0) (𝓝 (L.symm w)) := by
      refine hs.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT hT0] with θ hθ
      have h1 := hmul θ ⟨hθ.1.le, hθ.2⟩
      rw [slope_def_module, hf0, sub_zero, sub_zero, norm_smul, norm_inv,
        Real.norm_of_nonneg hθ.1.le, mul_smul, ← h1]
    have h1 := tendsto_nhds_unique hs' (hs.norm.smul_const (axisEnd j))
    refine ⟨‖L.symm w‖, norm_pos_iff.2 fun h => hw0 ?_, ?_⟩
    · simpa using h
    · rw [← hLv, ← map_smul, ← h1, L.apply_symm_apply]

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- The branch of a plane diagram that leaves a crossing along a dart, from the crossing on. -/
def ray (o : P.Orientation) (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ)
    (d : P.Dart) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  D (comp d) (par d + o.sgn d * θ)

/-- The edges of a plane diagram with a marked code: every edge runs from the dart at one end to
the dart at the other, off the crossings, and different edges do not meet. -/
private theorem exists_length (h : P.IsMarking o D comp par) : ∃ len : P.Dart → ℝ,
    (∀ d, 0 < len d) ∧ (∀ d, len (P.edge d) = len d) ∧
    (∀ d θ, ray o D comp par (P.edge d) (len d - θ) = ray o D comp par d θ) ∧
    (∀ d, ∀ θ ∈ Ioo 0 (len d), ray o D comp par d θ ∉ D.crossings) ∧
    (∀ d d', ∀ θ ∈ Ioo 0 (len d), ∀ θ' ∈ Ioo 0 (len d'),
      ray o D comp par d θ = ray o D comp par d' θ' →
        (d' = d ∧ θ' = θ) ∨ (d' = P.edge d ∧ θ' = len d - θ)) ∧
    ∀ i t, D i t ∉ D.crossings → (∃ u, D i u ∈ D.crossings) →
      ∃ d, ∃ θ ∈ Ioo 0 (len d), D i t = ray o D comp par d θ := by
  obtain ⟨A, hcurve, -, rfl, rfl⟩ := h.toRaw.exists_complexDrawing
  have hray : ∀ (d : P.Dart) (θ : ℝ), A.curve (A.comp d) (A.par d + o.sgn d * θ) =
      planeToComplex (ray o D A.comp A.par d θ) := fun d θ => hcurve _ _
  have hback : ∀ (d : P.Dart) (θ : ℝ),
      ray o D A.comp A.par (P.edge d) (A.len d - θ) = ray o D A.comp A.par d θ :=
    fun d θ => (D.apply_eq_of_sameParam (A.sameParam_arc d θ)).symm
  have hedge : ∀ d : P.Dart, A.len (P.edge d) = A.len d := A.len_edge
  have hoff : ∀ d : P.Dart, ∀ θ ∈ Ioo 0 (A.len d), ray o D A.comp A.par d θ ∉ D.crossings := by
    rintro d θ hθ ⟨i, j, s, t, hi, hj, hne⟩
    have h1 : ∀ i s, D i s = ray o D A.comp A.par d θ →
        SameParam i (A.comp d) s (A.par d + o.sgn d * θ) := fun i s he =>
      A.isSimple_arc d hθ i s (by rw [hcurve, hcurve]; exact congrArg planeToComplex he)
    exact hne ((h1 i s hi).trans (h1 j t hj).symm)
  have hout : ∀ d : P.Dart, ∀ θ ∈ Ioo 0 (A.len d), ∃ (e : P.Dart) (t : ℝ), o.out e = true ∧
      t ∈ Ioo 0 (A.step e) ∧ ray o D A.comp A.par d θ = ray o D A.comp A.par e t ∧
        ((e = d ∧ t = θ) ∨ (e = P.edge d ∧ t = A.len d - θ)) := by
    intro d θ hθ
    by_cases hd : o.out d = true
    · exact ⟨d, θ, hd, by rwa [show A.step d = A.len d from (if_pos hd).symm], rfl,
        Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨P.edge d, A.len d - θ, by rw [o.out_edge]; simpa using hd, ?_, (hback d θ).symm,
        Or.inr ⟨rfl, rfl⟩⟩
      rw [show A.step (P.edge d) = A.len d from (if_neg hd).symm]
      exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  refine ⟨A.len, A.len_pos, hedge, hback, hoff, fun d d' θ hθ θ' hθ' he => ?_,
    fun i t ht hi => ?_⟩
  · obtain ⟨e, t, ho, ht, h1, h2⟩ := hout d θ hθ
    obtain ⟨e', t', ho', ht', h1', h2'⟩ := hout d' θ' hθ'
    have h3 : A.curve (A.comp e') (A.par e' + t') = A.curve (A.comp e) (A.par e + t) := by
      have h5 := congrArg planeToComplex (h1'.symm.trans (he.symm.trans h1))
      rw [← hray, ← hray, o.sgn_of_out ho, o.sgn_of_out ho', one_mul, one_mul] at h5
      exact h5
    obtain ⟨rfl, h4⟩ := A.eq_of_curve_eq_of_mem (d := e) (d' := e') ho ho'
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ h3
    obtain rfl : t' = t := by linarith
    rcases h2 with ⟨rfl, rfl⟩ | ⟨h2, h2t⟩ <;> rcases h2' with ⟨h2', h2t'⟩ | ⟨h2', h2t'⟩
    · exact Or.inl ⟨h2'.symm, h2t'.symm⟩
    · refine Or.inr ⟨by rw [h2', P.edge_edge], ?_⟩
      rw [h2', hedge]
      linarith
    · exact Or.inr ⟨h2'.symm.trans h2, h2t'.symm.trans h2t⟩
    · have h6 : d' = d := by rw [← P.edge_edge d, ← h2, h2', P.edge_edge]
      subst h6
      exact Or.inl ⟨rfl, by linarith⟩
  · obtain ⟨d, a, b, hat, htb, hd, ha, -, hfree⟩ := h.exists_free_Ioo ht hi
    have h1 : ∀ θ, ray o D A.comp A.par d θ = D i (a + θ) := fun θ => by
      have h2 : ray o D A.comp A.par d θ = D i (a + o.sgn d * θ) :=
        D.apply_eq_of_sameParam (ha.add_right _)
      rw [h2, o.sgn_of_out hd, one_mul]
    refine ⟨d, t - a, ⟨sub_pos.2 hat, ?_⟩, by rw [h1, add_sub_cancel]⟩
    by_contra hle
    refine hfree (a + A.len d) ⟨by linarith [A.len_pos d], by linarith⟩ ?_
    rw [← h1, ← hback, sub_self]
    have h2 := h.mem_crossings (P.edge d)
    rwa [← add_zero (A.par (P.edge d)), ← mul_zero (o.sgn (P.edge d))] at h2

section Boxes

variable {φ : P.Crossing → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The determinant of multiples of two vectors. -/
private theorem planeDet_smul (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (a • u) (b • v) = a * b * planeDet u v := by
  simpa using planeDet_combo a 0 0 b u v

/-- The determinant of the images of two vectors under a linear map. -/
private theorem planeDet_map (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (u v : ℝ × ℝ) :
    planeDet (L u) (L v) = planeDet (L (1, 0)) (L (0, 1)) * (u.1 * v.2 - u.2 * v.1) := by
  have h : ∀ u : ℝ × ℝ, L u = u.1 • L (1, 0) + u.2 • L (0, 1) := fun u => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [h u, h v, planeDet_combo, mul_comm]

/-- Disjoint boxes about points `x c` of the plane, in which the diagram `D` consists of two
branches that cross.  The map `φ c` carries the square `[-1, 1]²` onto the box of `x c` and
preserves the orientation; the diagram meets the box only in the images of the two axes, and the
overcrossing runs along the horizontal axis. -/
structure IsBoxSystem {ι : Type*} (D : PlaneDiagram k) (x : ι → EuclideanSpace ℝ (Fin 2))
    (φ : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  contDiff : ∀ c, ContDiff ℝ 1 (φ c)
  injOn : ∀ c, InjOn (φ c) (Icc (-1) 1)
  planeDet_pos : ∀ c, ∀ p ∈ Icc (-1 : ℝ × ℝ) 1,
    0 < planeDet (fderiv ℝ (φ c) p (1, 0)) (fderiv ℝ (φ c) p (0, 1))
  disjoint : Pairwise fun c c' => Disjoint (φ c '' Icc (-1) 1) (φ c' '' Icc (-1) 1)
  apply_zero : ∀ c, φ c 0 = x c
  axes : ∀ c, ∀ p ∈ Icc (-1 : ℝ × ℝ) 1, φ c p ∈ ⋃ i, range (D i) → p.1 = 0 ∨ p.2 = 0
  over : ∀ c i t, D i t = x c → D.IsOver i t →
    planeDet (deriv (D i) t) (fderiv ℝ (φ c) 0 (1, 0)) = 0

/-- A point of the boxes lies in one box, at one place. -/
theorem IsBoxSystem.eq_of_eq {ι : Type*} {x : ι → EuclideanSpace ℝ (Fin 2)}
    {φ : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsBoxSystem D x φ) {c c' : ι} {p p' : ℝ × ℝ}
    (hp : p ∈ Icc (-1 : ℝ × ℝ) 1) (hp' : p' ∈ Icc (-1 : ℝ × ℝ) 1) (he : φ c p = φ c' p') :
    c = c' ∧ p = p' := by
  have hc : c = c' := by
    by_contra hne
    exact disjoint_left.1 (hφ.disjoint hne) ⟨p, hp, rfl⟩ ⟨p', hp', he.symm⟩
  subst hc
  exact ⟨rfl, hφ.injOn c hp hp' he⟩

/-- **The darts in the boxes.** Let disjoint boxes about the crossings of a marked plane diagram be
given, whose axes are the branches, the overcrossing one horizontal.  Every dart leaves its box at
an end of an axis, in the counterclockwise order, the darts of the overcrossing strand at the ends
of the horizontal axis. -/
private theorem exists_turn (h : P.IsMarking o D comp par)
    (hφ : IsBoxSystem D (fun c => D (comp (c, 0)) (par (c, 0))) φ)
    {len : P.Dart → ℝ} (hlen : ∀ d, 0 < len d)
    (hback : ∀ d θ, ray o D comp par (P.edge d) (len d - θ) = ray o D comp par d θ)
    (hoff : ∀ d, ∀ θ ∈ Ioo 0 (len d), ray o D comp par d θ ∉ D.crossings)
    (hmeet : ∀ d d', ∀ θ ∈ Ioo 0 (len d), ∀ θ' ∈ Ioo 0 (len d'),
      ray o D comp par d θ = ray o D comp par d' θ' →
        (d' = d ∧ θ' = θ) ∨ (d' = P.edge d ∧ θ' = len d - θ)) :
    ∃ (t : P.Crossing → ZMod 4) (a : P.Dart → ℝ), ∀ d, a d ∈ Ioo 0 (len d) ∧
      ray o D comp par d (a d) = φ d.1 (axisEnd (d.2 + t d.1)) ∧
      (∀ θ ∈ Icc 0 (a d), ∃ r ∈ Icc (0 : ℝ) 1,
        ray o D comp par d θ = φ d.1 (r • axisEnd (d.2 + t d.1))) ∧
      (∀ r ∈ Ioc (0 : ℝ) 1, ∃ θ ∈ Ioc 0 (a d),
        ray o D comp par d θ = φ d.1 (r • axisEnd (d.2 + t d.1))) ∧
      (P.isOver d = true ↔ d.2 + t d.1 = 0 ∨ d.2 + t d.1 = 2) := by
  obtain ⟨hφ, hinj, hpos, hdisj, h0, hD, hover⟩ := hφ
  have h0Q : (0 : ℝ × ℝ) ∈ Icc (-1 : ℝ × ℝ) 1 := by
    constructor <;> constructor <;> norm_num
  have hray0 : ∀ d, ray o D comp par d 0 = φ d.1 0 := fun d => by
    rw [ray, mul_zero, add_zero, h0, h.apply_dart_eq]
  have hcross : ∀ c, φ c 0 ∈ D.crossings := fun c => by rw [h0]; exact h.mem_crossings (c, 0)
  have hdir : ∀ d, HasDerivAt (ray o D comp par d) (o.sgn d • deriv (D (comp d)) (par d)) 0 := by
    intro d
    have h1 : HasDerivAt (D (comp d)) (deriv (D (comp d)) (par d)) (par d + o.sgn d * 0) := by
      rw [mul_zero, add_zero]
      exact ((D.contDiff (comp d)).differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun θ : ℝ => par d + o.sgn d * θ) (o.sgn d) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (o.sgn d)).const_add (par d)
    exact h1.scomp 0 h2
  have hsgn : ∀ d, o.sgn d ≠ 0 := fun d => by unfold PD.Orientation.sgn; split_ifs <;> norm_num
  have hex := fun d => exists_exit (hφ d.1) (hinj d.1) (hpos d.1) (g := ray o D comp par d)
    ((D.contDiff (comp d)).continuous.comp (by fun_prop)) (hlen d) (hray0 d)
    (fun θ hθ θ' hθ' he => ((hmeet d d θ hθ θ' hθ' he).resolve_right fun h =>
      P.edge_ne d h.1.symm).2.symm)
    (fun θ hθ he => hoff d θ hθ (he ▸ hcross d.1))
    (fun hB => by
      have h1 : ray o D comp par d (len d) = φ (P.edge d).1 0 := by
        rw [← hback, sub_self, hray0]
      rw [h1] at hB ⊢
      by_contra hne
      have hc : (P.edge d).1 ≠ d.1 := fun hc => hne (by rw [hc])
      exact disjoint_left.1 (hdisj hc) ⟨0, h0Q, rfl⟩ hB)
    (fun p hp hr => hD d.1 p hp (by
      obtain ⟨θ, hθ⟩ := hr
      exact mem_iUnion.2 ⟨comp d, _, hθ⟩))
    (hdir d) (smul_ne_zero (hsgn d) (D.deriv_ne_zero _ _))
  choose j a ha haj hray hray' ρ hρ hw using hex
  have hrot : ∀ d, j (P.rot d) = j d + 1 := by
    intro d
    have h1 := h.planeDet_rot_pos d
    rw [hw d, hw (P.rot d), planeDet_smul] at h1
    change 0 < _ * planeDet (fderiv ℝ (φ d.1) 0 (axisEnd (j d))) (fderiv ℝ (φ d.1) 0 _) at h1
    rw [planeDet_map] at h1
    refine (det_axisEnd _ _).1 ?_
    have h2 := hpos d.1 0 h0Q
    have h3 := mul_pos (hρ d) (hρ (P.rot d))
    exact (pos_iff_pos_of_mul_pos ((pos_iff_pos_of_mul_pos h1).1 h3)).1 h2
  have hj : ∀ d : P.Dart, j d = d.2 + j (d.1, 0) := by
    rintro ⟨c, i⟩
    have h1 : ∀ n : ℕ, j (c, (n : ZMod 4)) = n + j (c, 0) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast
        rw [show j (c, (n : ZMod 4) + 1) = j (c, (n : ZMod 4)) + 1 from hrot (c, _), ih]
        ring
    simpa using h1 i.val
  have hO : ∀ d, P.isOver d = true → (axisEnd (j d)).2 = 0 := by
    intro d hd
    have h1 := hover d.1 _ _ (by rw [← h0, ← hray0 d, ray, mul_zero, add_zero])
      ((h.isOver_iff d).1 hd)
    have h2 : planeDet (o.sgn d • deriv (D (comp d)) (par d))
        ((1 : ℝ) • fderiv ℝ (φ d.1) 0 (1, 0)) = 0 := by rw [planeDet_smul, h1, mul_zero]
    rw [hw d, planeDet_smul, planeDet_map] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_left (by simpa using (hρ d).ne')
    simpa using (mul_eq_zero.1 h3).resolve_left (hpos d.1 0 h0Q).ne'
  refine ⟨fun c => j (c, 0), a, fun d => ?_⟩
  rw [← hj d]
  refine ⟨ha d, haj d, hray d, hray' d, fun h1 => (axisEnd_snd_eq_zero_iff _).1 (hO d h1),
    fun h1 => ?_⟩
  by_contra h2
  have h3 := hO (P.rot d) (by
    rw [show P.isOver (P.rot d) = !P.isOver d from P.isOver_rot d.1 d.2]
    simpa using h2)
  rw [hrot, axisEnd_snd_eq_zero_iff] at h3
  have key : ∀ l : ZMod 4, l = 0 ∨ l = 2 → ¬ (l + 1 = 0 ∨ l + 1 = 2) := by decide
  exact key _ h1 h3

/-- **The arcs between the boxes.** Let boxes about the crossings of a marked plane diagram be
given.  The diagram consists, outside the boxes, of the components without crossings and of one arc
for every edge of the code, which joins the ends of two half axes.  These ends follow each other
counterclockwise as the darts do, and the darts of the overcrossing strand are at the ends of the
horizontal axis. -/
theorem exists_arcs (h : P.IsMarking o D comp par)
    (hφ : IsBoxSystem D (fun c => D (comp (c, 0)) (par (c, 0))) φ) :
    ∃ (t : P.Crossing → ZMod 4) (A : P.Dart → C(unitInterval, EuclideanSpace ℝ (Fin 2))),
      (∀ d, P.isOver d = true ↔ d.2 + t d.1 = 0 ∨ d.2 + t d.1 = 2) ∧
      (∀ d, A d 0 = φ d.1 (axisEnd (d.2 + t d.1))) ∧
      (∀ d x, A (P.edge d) (unitInterval.symm x) = A d x) ∧
      (∀ d d' x y, A d x = A d' y → d' = d ∧ y = x ∨ d' = P.edge d) ∧
      (∀ d x, A d x ∈ ⋃ c, φ c '' Icc (-1) 1 → x = 0 ∨ x = 1) ∧
      (∀ d, range (A d) ⊆ range (D (comp d))) ∧
      (∀ i, (∀ u, D i u ∉ D.crossings) →
        Disjoint (range (D i)) ((⋃ d, range (A d)) ∪ ⋃ c, φ c '' Icc (-1) 1)) ∧
      (∀ d, ∀ θ > 0, (∀ θ' ∈ Ioc 0 θ, ray o D comp par d θ' ∉ D.crossings) →
        ray o D comp par d θ ∉ ⋃ c, φ c '' Icc (-1) 1 → ray o D comp par d θ ∈ range (A d)) ∧
      ∀ i, (∃ u, D i u ∈ D.crossings) →
        range (D i) \ ⋃ c, φ c '' Icc (-1) 1 ⊆ ⋃ d, range (A d) := by
  obtain ⟨len, hlen, hedge, hback, hoff, hmeet, hcover⟩ := exists_length h
  obtain ⟨t, a, hta⟩ := exists_turn h hφ hlen hback hoff hmeet
  have hcross : ∀ c, φ c 0 ∈ D.crossings := fun c => by
    rw [hφ.apply_zero]
    exact h.mem_crossings (c, 0)
  have hbox : ∀ c, ∀ p ∈ Icc (-1 : ℝ × ℝ) 1, φ c p ∈ ⋃ i, range (D i) → p ≠ 0 →
      ∃ d : P.Dart, ∃ θ ∈ Ioc 0 (a d), φ c p = ray o D comp par d θ := by
    intro c p hp hD hp0
    obtain ⟨l, hl⟩ := exists_axisEnd (hφ.axes c p hp hD) hp0
    have hle : ‖p‖ ≤ 1 := max_le (abs_le.2 ⟨hp.1.1, hp.2.1⟩) (abs_le.2 ⟨hp.1.2, hp.2.2⟩)
    obtain ⟨θ, hθ, he⟩ := (hta (c, l - t c)).2.2.2.1 ‖p‖ ⟨norm_pos_iff.2 hp0, hle⟩
    refine ⟨(c, l - t c), θ, hθ, he.symm ▸ ?_⟩
    rw [sub_add_cancel, ← hl]
  have hins : ∀ d, ∀ θ ∈ Ioo 0 (len d), ray o D comp par d θ ∈ ⋃ c, φ c '' Icc (-1) 1 →
      θ ≤ a d ∨ len d - a (P.edge d) ≤ θ := by
    intro d θ hθ hm
    obtain ⟨c, p, hp, he⟩ := mem_iUnion.1 hm
    obtain ⟨d', θ', hθ', he'⟩ := hbox c p hp (he ▸ mem_iUnion.2 ⟨comp d, _, rfl⟩) fun h0 =>
      hoff d θ hθ (by rw [← he, h0]; exact hcross c)
    rcases hmeet d d' θ hθ θ' ⟨hθ'.1, hθ'.2.trans_lt (hta d').1.2⟩ (he.symm.trans he') with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hθ'.2
    · exact Or.inr (by linarith [hθ'.2])
  have hins' : ∀ d, ∀ θ ∈ Icc 0 (a d), ray o D comp par d θ ∈ ⋃ c, φ c '' Icc (-1) 1 := by
    intro d θ hθ
    obtain ⟨r, hr, he⟩ := (hta d).2.2.1 θ hθ
    exact mem_iUnion.2 ⟨d.1, _, convex_square.smul_mem_of_zero_mem (by
      constructor <;> constructor <;> norm_num) (axisEnd_mem _) hr, he.symm⟩
  have hlt : ∀ d, a d < len d - a (P.edge d) := by
    intro d
    by_contra hle
    obtain ⟨r, hr, he⟩ := (hta (P.edge d)).2.2.1 (len d - a d)
      ⟨by linarith [(hta d).1.2], by linarith⟩
    rw [hback, (hta d).2.1] at he
    obtain ⟨h1, h2⟩ := hφ.eq_of_eq (axisEnd_mem _) (convex_square.smul_mem_of_zero_mem (by
        constructor <;> constructor <;> norm_num) (axisEnd_mem _) hr) he
    have h3 := congrArg norm h2
    rw [norm_smul, norm_axisEnd, norm_axisEnd, mul_one, Real.norm_of_nonneg hr.1] at h3
    rw [← h3, one_smul] at h2
    have h4 := axisEnd_injective h2
    rw [h1] at h4
    exact P.edge_ne d (Prod.ext h1 (add_right_cancel h4)).symm
  have hIoo : ∀ d (x : unitInterval), AffineMap.lineMap (a d) (len d - a (P.edge d)) (x : ℝ) ∈
      Ioo 0 (len d) := fun d x => by
    have h1 := (convex_Icc (a d) (len d - a (P.edge d))).lineMap_mem ⟨le_rfl, (hlt d).le⟩
      ⟨(hlt d).le, le_rfl⟩ x.2
    exact ⟨(hta d).1.1.trans_le h1.1, h1.2.trans_lt (by linarith [(hta (P.edge d)).1.1])⟩
  have hmem : ∀ d, ∀ θ ∈ Ioo 0 (len d), ray o D comp par d θ ∉ ⋃ c, φ c '' Icc (-1) 1 →
      ∃ x : unitInterval, ray o D comp par d (AffineMap.lineMap (a d) (len d - a (P.edge d))
        (x : ℝ)) = ray o D comp par d θ := by
    intro d θ hθ hb
    have h1 : a d ≤ θ := by
      by_contra hle
      exact hb (hins' d θ ⟨hθ.1.le, by linarith⟩)
    have h2 : θ ≤ len d - a (P.edge d) := by
      by_contra hle
      refine hb ?_
      rw [← hback]
      exact hins' (P.edge d) (len d - θ) ⟨by linarith [hθ.2], by linarith⟩
    have h3 : θ ∈ segment ℝ (a d) (len d - a (P.edge d)) := by
      rw [segment_eq_Icc (hlt d).le]
      exact ⟨h1, h2⟩
    rw [segment_eq_image_lineMap] at h3
    obtain ⟨x, hx, rfl⟩ := h3
    exact ⟨⟨x, hx⟩, rfl⟩
  have hfree : ∀ i, (∀ u, D i u ∉ D.crossings) → ∀ d, ∀ θ ∈ Ioo 0 (len d), ∀ u,
      D i u ≠ ray o D comp par d θ := by
    intro i hi d θ hθ u he
    have h1 : SameParam i (comp d) u (par d + o.sgn d * θ) := by
      by_contra hne
      exact hoff d θ hθ ⟨_, _, _, _, he, rfl, hne⟩
    exact hi (par d) (h1.1 ▸ h.mem_crossings d)
  refine ⟨t, fun d => ⟨fun x => ray o D comp par d
    (AffineMap.lineMap (a d) (len d - a (P.edge d)) (x : ℝ)), ?_⟩, fun d => (hta d).2.2.2.2,
    fun d => ?_, fun d x => ?_, fun d d' x y he => ?_, fun d x hx => ?_, fun d => ?_,
    fun i hi => ?_, fun d θ hθ hc hb => ?_, fun i hi => ?_⟩
  · have h1 := (D.contDiff (comp d)).continuous
    have h2 : Continuous fun θ : ℝ => par d + o.sgn d * θ := by fun_prop
    exact (h1.comp h2).comp (AffineMap.lineMap_continuous.comp continuous_subtype_val)
  · change ray o D comp par d (AffineMap.lineMap _ _ (0 : ℝ)) = _
    rw [AffineMap.lineMap_apply_zero, (hta d).2.1]
  · change ray o D comp par (P.edge d) (AffineMap.lineMap (a (P.edge d))
      (len (P.edge d) - a (P.edge (P.edge d))) (unitInterval.symm x : ℝ)) =
        ray o D comp par d (AffineMap.lineMap (a d) (len d - a (P.edge d)) (x : ℝ))
    rw [← hback d, hedge, P.edge_edge, unitInterval.coe_symm_eq]
    congr 1
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
    ring
  · refine (hmeet d d' _ (hIoo d x) _ (hIoo d' y) he).imp (fun h1 => ?_) And.left
    obtain ⟨rfl, h1⟩ := h1
    exact ⟨rfl, Subtype.ext (AffineMap.lineMap_injective ℝ (hlt d').ne h1)⟩
  · have h2 := AffineMap.lineMap_apply_module (k := ℝ) (a d) (len d - a (P.edge d)) (x : ℝ)
    rw [smul_eq_mul, smul_eq_mul] at h2
    refine (hins d _ (hIoo d x) hx).imp (fun h1 => Subtype.ext ?_) fun h1 => Subtype.ext ?_
    · have h3 : (x : ℝ) * (len d - a (P.edge d) - a d) ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_left h3 (sub_pos.2 (hlt d))) x.2.1
    · have h3 : (1 - (x : ℝ)) * (len d - a (P.edge d) - a d) ≤ 0 := by linarith
      exact le_antisymm x.2.2 (sub_nonpos.1 (nonpos_of_mul_nonpos_left h3 (sub_pos.2 (hlt d))))
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ (hx | hx)
    · obtain ⟨d, x, hx⟩ := mem_iUnion.1 hx
      exact hfree i hi d _ (hIoo d x) u hx.symm
    · obtain ⟨c, p, hp, hx⟩ := mem_iUnion.1 hx
      obtain ⟨d, θ, hθ, he⟩ := hbox c p hp (hx ▸ mem_iUnion.2 ⟨i, u, rfl⟩) fun h0 =>
        hi u (by rw [← hx, h0]; exact hcross c)
      exact hfree i hi d θ ⟨hθ.1, hθ.2.trans_lt (hta d).1.2⟩ u (hx.symm.trans he)
  · refine hmem d θ ⟨hθ, ?_⟩ hb
    by_contra hle
    refine hc (len d) ⟨hlen d, not_lt.1 hle⟩ ?_
    rw [← hback, sub_self, ray, mul_zero, add_zero]
    exact h.mem_crossings _
  · rintro _ ⟨⟨u, rfl⟩, hb⟩
    obtain ⟨d, θ, hθ, he⟩ := hcover i u (fun hc => by
      obtain ⟨c, -, hc⟩ := h.bijOn.surjOn hc
      refine hb (mem_iUnion.2 ⟨c, 0, ?_, (hφ.apply_zero c).trans hc⟩)
      constructor <;> constructor <;> norm_num) hi
    obtain ⟨x, hx⟩ := hmem d θ hθ (he ▸ hb)
    exact mem_iUnion.2 ⟨d, x, hx.trans he.symm⟩

end Boxes

end Checks.PlaneStates
