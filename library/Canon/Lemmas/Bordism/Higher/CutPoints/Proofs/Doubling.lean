import Canon.CobordismSingularities.Test.Proofs.Equivalences
import Canon.Lemmas.Bordism.Higher.CutPoints.Change
import Canon.Lemmas.Bordism.Higher.CutPoints.Union
import Canon.Lemmas.CobordismProgram.Bisimplicial.DiagonalMono
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Doubling the times of bordisms with cut points

Doubling all times deforms the framed bordisms that are cut transversally within a distance `w / 2`
of the cut points into those that are so within the distance `w`.  The deformation multiplies the
times by a factor between one and two, which depends on the parameter.  Hence the bordisms of width
one are weakly equivalent to those of some positive width.

## Main definition

* `HigherBord.CutData.stretch τ p`: the times multiplied by the factor with the values `τ`.

## Main results

* `HigherBord.CutCondition.isWeakEquivalence_wide_union`: closed manifolds.
* `HigherBord.CutCondition.isWeakEquivalence_wideBoundary_union`: manifolds with boundary.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HigherCat CobordismProgram.Fold
open CobordismSingularities.Test (KeepsSub restrictPairing restrictPairing_ι mk_eq_of_pairing)

open scoped ContDiff

namespace HigherBord

noncomputable section

variable {n d l l' m : ℕ} {k : Fin d → ℕ}

/-- A factor between one and two: `1` for the values `0` at the vertices and `2` for the
values `1`. -/
def stretchFactor (τ x : Fin (l + 1) → ℝ) : ℝ :=
  1 + Real.smoothTransition (∑ i, τ i * x i)

/-- The factor is smooth. -/
theorem contDiff_stretchFactor (τ : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (stretchFactor τ) :=
  contDiff_const.add (Real.smoothTransition.contDiff.comp
    (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)))

/-- The factor is at least one. -/
theorem one_le_stretchFactor (τ x : Fin (l + 1) → ℝ) : 1 ≤ stretchFactor τ x :=
  le_add_of_nonneg_right (Real.smoothTransition.nonneg _)

/-- The factor is positive. -/
theorem stretchFactor_pos (τ x : Fin (l + 1) → ℝ) : 0 < stretchFactor τ x :=
  one_pos.trans_le (one_le_stretchFactor τ x)

/-- The factor is one for the values zero. -/
theorem stretchFactor_zero (x : Fin (l + 1) → ℝ) : stretchFactor (fun _ => 0) x = 1 := by
  simp [stretchFactor]

/-- The factor is two for the values one. -/
theorem stretchFactor_one (s : ExtSimplex l) : stretchFactor (fun _ => 1) s.1 = 2 := by
  simp only [stretchFactor, one_mul, s.2, Real.smoothTransition.one_of_one_le le_rfl]
  norm_num

/-- The factor is natural in the maps of extended simplices. -/
theorem stretchFactor_map (f : Fin (l' + 1) → Fin (l + 1)) (τ : Fin (l + 1) → ℝ)
    (s : ExtSimplex l') : stretchFactor τ (ExtSimplex.map f s).1 = stretchFactor (τ ∘ f) s.1 := by
  refine congrArg (fun x => 1 + Real.smoothTransition x) ?_
  have h : ∀ j, (ExtSimplex.map f s).1 j = ∑ i ∈ Finset.univ.filter (fun i => f i = j), s.1 i :=
    fun j => by simp [ExtSimplex.map, ExtSimplex.pushforward]
  simp only [h, Finset.mul_sum, Function.comp_apply]
  rw [← Finset.sum_fiberwise Finset.univ f fun i => τ (f i) * s.1 i]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- Dividing all times by the factor is a change of the times. -/
theorem isTimeChange_stretchFactor (τ : Fin (l + 1) → ℝ) : IsTimeChange (d := d)
    (fun _ t s => t / stretchFactor τ s.1) fun _ _ s => (stretchFactor τ s.1)⁻¹ where
  smooth _ := ⟨fun p => p.1 / stretchFactor τ p.2, contDiff_fst.div
    ((contDiff_stretchFactor τ).comp contDiff_snd) fun p => (stretchFactor_pos τ _).ne',
      fun _ _ => rfl⟩
  hasDerivAt _ t s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (stretchFactor τ s.1)⁻¹
  pos _ _ s := inv_pos.2 (stretchFactor_pos τ s.1)

/-- The cut points multiplied by the factor. -/
def CutSimplex.stretch {k : ℕ} (τ : Fin (l + 1) → ℝ) (t : CutSimplex k l) : CutSimplex k l where
  t j s := stretchFactor τ s.1 * t.t j s
  smooth_t j := by
    obtain ⟨G, hG, h⟩ := t.smooth_t j
    exact ⟨fun x => stretchFactor τ x * G x, (contDiff_stretchFactor τ).mul hG, fun s =>
      congrArg (_ * ·) (h s)⟩
  mono i j h s := mul_le_mul_of_nonneg_left (t.mono i j h s) (stretchFactor_pos τ s.1).le

namespace CutData

/-- All times multiplied by the factor. -/
def stretch (τ : Fin (l + 1) → ℝ) (p : CutData n d m k l) : CutData n d m k l :=
  p.change (fun _ t s => t / stretchFactor τ s.1) (fun _ _ s => (stretchFactor τ s.1)⁻¹)
    fun i => (p.cut i).stretch τ

variable {p : CutData n d m k l} {w w' : ℝ}

/-- The stretching is natural in the maps of extended simplices. -/
theorem stretch_spatial (f : Fin (l' + 1) → Fin (l + 1)) (τ : Fin (l + 1) → ℝ)
    (p : CutData n d m k l) : (p.stretch τ).spatial f = (p.spatial f).stretch (τ ∘ f) := by
  refine CutData.ext (funext fun i => CutSimplex.ext (funext₂ fun j s => ?_)) (funext fun β => ?_)
  · exact congrArg (· * _) (stretchFactor_map f τ s)
  · ext z
    refine Iff.of_eq (congrArg (· ∈ p.graph β) ?_)
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
      (Prod.ext rfl (funext fun i => ?_))) rfl
    · exact congrArg (z.1.1.2.1 i / ·) (stretchFactor_map f τ z.1.1.2.2)
    · exact congrArg (·⁻¹ * z.1.2.2 i) (stretchFactor_map f τ z.1.1.2.2)

/-- With the values zero nothing changes. -/
theorem stretch_zero (p : CutData n d m k l) : p.stretch (fun _ => 0) = p := by
  refine CutData.ext (funext fun i => CutSimplex.ext (funext₂ fun j s => ?_)) (funext fun β => ?_)
  · exact (congrArg (· * _) (stretchFactor_zero s.1)).trans (one_mul _)
  · ext z
    refine Iff.of_eq (congrArg (· ∈ p.graph β) ?_)
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
      (Prod.ext rfl (funext fun i => ?_))) rfl
    · exact (congrArg (z.1.1.2.1 i / ·) (stretchFactor_zero z.1.1.2.2.1)).trans (div_one _)
    · exact (congrArg (·⁻¹ * z.1.2.2 i) (stretchFactor_zero z.1.1.2.2.1)).trans (by simp)

/-- The cut points go to the cut points. -/
theorem stretch_cut (τ : Fin (l + 1) → ℝ) (p : CutData n d m k l) (i : Fin d) (j : Fin (k i + 1))
    (s : ExtSimplex l) : (((p.cut i).stretch τ).t j s) / stretchFactor τ s.1 = (p.cut i).t j s :=
  mul_div_cancel_left₀ _ (stretchFactor_pos τ s.1).ne'

/-- Distances from the cut points are divided by the factor. -/
theorem abs_sub_stretch_le {τ : Fin (l + 1) → ℝ} (hw : ∀ s : ExtSimplex l,
      w' ≤ stretchFactor τ s.1 * w) (i : Fin d) (j : Fin (k i + 1)) (s : ExtSimplex l) (x : ℝ)
    (hx : |x - ((p.cut i).stretch τ).t j s| ≤ w') :
    |x / stretchFactor τ s.1 - (p.cut i).t j s| ≤ w := by
  have h := stretchFactor_pos τ s.1
  rw [← stretch_cut τ, ← sub_div, abs_div, abs_of_pos h, div_le_iff₀' h]
  exact hx.trans (hw s)

/-- Closed manifolds stay closed manifolds. -/
theorem IsClosed.stretch (h : p.IsClosed) (τ : Fin (l + 1) → ℝ) : (p.stretch τ).IsClosed :=
  h.change (isTimeChange_stretchFactor τ) (stretch_cut τ p)

/-- The width is multiplied by the factor. -/
theorem IsWide.stretch (h : p.IsWide w) {τ : Fin (l + 1) → ℝ} (hw' : 0 ≤ w')
    (hw : ∀ s : ExtSimplex l, w' ≤ stretchFactor τ s.1 * w) : (p.stretch τ).IsWide w' :=
  h.change (isTimeChange_stretchFactor τ) hw' (abs_sub_stretch_le hw)

/-- The width of manifolds with boundary is multiplied by the factor. -/
theorem HasWideBoundary.stretch (h : p.HasWideBoundary w) {τ : Fin (l + 1) → ℝ} (hw' : 0 ≤ w')
    (hw : ∀ s : ExtSimplex l, w' ≤ stretchFactor τ s.1 * w) : (p.stretch τ).HasWideBoundary w' :=
  h.change (isTimeChange_stretchFactor τ) hw' (stretch_cut τ p) (abs_sub_stretch_le hw)

end CutData

/-- Let a homotopy from the identity keep two subcomplexes, and let its end carry the larger one
into the smaller one.  Then the inclusion of the smaller one is a weak equivalence. -/
theorem isWeakEquivalence_homOfLE_of_pairing {K : SSet.{0}} {A B : K.Subcomplex} (hAB : A ≤ B)
    {H : K ⊗ Δ[1] ⟶ K} (hA : KeepsSub A H) (hB : KeepsSub B H) (h₀ : SSet.ι₀ ≫ H = 𝟙 K)
    (h₁ : ∀ L, ∀ x ∈ B.obj L, (SSet.ι₁ ≫ H).app L x ∈ A.obj L) :
    IsWeakEquivalence (SSet.Subcomplex.homOfLE hAB) := by
  have h {S : K.Subcomplex} (hS : KeepsSub S H) {g : (S : SSet.{0}) ⟶ S}
      (hg : g ≫ S.ι = S.ι ≫ SSet.ι₁ ≫ H) : HomotopyClass.mk g = HomotopyClass.mk (𝟙 _) := by
    refine (mk_eq_of_pairing (restrictPairing H hS) ?_ ?_).symm
    · rw [← cancel_mono S.ι, Category.assoc, restrictPairing_ι, SSet.ι₀_comp_assoc, h₀,
        Category.comp_id, Category.id_comp]
    · rw [← cancel_mono S.ι, Category.assoc, restrictPairing_ι, SSet.ι₁_comp_assoc, hg]
  let r : (B : SSet.{0}) ⟶ A := SSet.Subcomplex.lift (B.ι ≫ SSet.ι₁ ≫ H) (by
    rintro L _ ⟨x, rfl⟩
    exact h₁ L x.1 x.2)
  exact isWeakEquivalence_of_homotopyInverse _ r (h hA rfl) (h hB rfl)

namespace CutCondition

variable {C : ℝ → CutCondition n d}
  (hC : ∀ {m l : ℕ} {k : Fin d → ℕ} {p : CutData n d m k l} {w w' : ℝ} (τ : Fin (l + 1) → ℝ),
    0 < w' → (∀ s : ExtSimplex l, w' ≤ stretchFactor τ s.1 * w) → (C w).Holds p →
      (C w').Holds (p.stretch τ))

/-- The homotopy that doubles the times. -/
def stretchPairing (M : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((union C).bord.obj M).obj K ⊗ Δ[1] ⟶ ((union C).bord.obj M).obj K where
  app L := ↾fun x => ⟨x.1.1.stretch fun j =>
    (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ), x.1.2.imp fun w h =>
      ⟨h.1, hC _ h.1 (fun _ => le_mul_of_one_le_left h.1.le (one_le_stretchFactor _ _)) h.2⟩⟩
  naturality L L' f := by
    ext x : 3
    exact (Subtype.ext (CutData.stretch_spatial f.unop.toOrderHom _ x.1.1)).symm

include hC in
/-- **Stretching the times** makes the condition for the width one weakly equivalent to the
condition for some positive width, when it turns widths into widths multiplied by the factor. -/
theorem isWeakEquivalence_ofLE_union (M : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((ofLE (fun h => ⟨1, one_pos, h⟩) :
      (C 1).bord ⟶ (union C).bord).app M).app K) := by
  have hle {m l : ℕ} {k : Fin d → ℕ} {p : CutData n d m k l} {w w' : ℝ} (hw' : 0 < w')
      (h : w' ≤ w) (hp : (C w).Holds p) : (C w').Holds p :=
    p.stretch_zero ▸ hC _ hw' (fun s => by rwa [stretchFactor_zero, one_mul]) hp
  let A (j : ℕ) : (((union C).bord.obj M).obj K).Subcomplex :=
    { obj := fun L => {x | (C ((1 / 2) ^ j)).Holds x.1}
      map := fun f x hx => (C _).spatial f.unop.toOrderHom hx }
  have hA (j : ℕ) : A j ≤ A (j + 1) := fun L x hx => hle (by positivity)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) j.le_succ) hx
  have hH (j : ℕ) : KeepsSub (A j) (stretchPairing hC M K) := fun L x a hx => hC _ (by positivity)
    (fun _ => le_mul_of_one_le_left (by positivity) (one_le_stretchFactor _ _)) hx
  have hι : IsWeakEquivalence (A 0).ι := by
    refine CobordismProgram.Bisimplicial.isWeakEquivalence_ι_of_chain A hA (fun L x => ?_)
      fun j => isWeakEquivalence_homOfLE_of_pairing (hA j) (hH j) (hH (j + 1)) ?_ fun L x hx => ?_
    · obtain ⟨w, hw, hx⟩ := x.2
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hw (one_half_lt_one (α := ℝ))
      exact ⟨j, hle (by positivity) hj.le hx⟩
    · ext L x
      exact Subtype.ext ((congrArg (CutData.stretch · x.1)
        (funext fun _ => Nat.cast_zero)).trans x.1.stretch_zero)
    · refine hC _ (by positivity) (fun s => ?_) hx
      refine (Eq.trans ?_ (congrArg (stretchFactor · s.1 * _)
        (funext fun _ => Nat.cast_one.symm))).le
      rw [stretchFactor_one, pow_succ]
      ring
  let f : ((C 1).bord.obj M).obj K ⟶ ((union C).bord.obj M).obj K :=
    ((ofLE fun h => ⟨1, one_pos, h⟩ : (C 1).bord ⟶ (union C).bord).app M).app K
  have hf : SSet.Subcomplex.range f = A 0 := by
    ext L x
    refine (Set.mem_range.trans ⟨?_, fun hx => ⟨⟨x.1, ?_⟩, rfl⟩⟩)
    · rintro ⟨y, rfl⟩
      exact (congrArg (fun w => (C w).Holds y.1) (pow_zero _)).mpr y.2
    · exact (congrArg (fun w => (C w).Holds x.1) (pow_zero _)).mp hx
  have : Mono f := (NatTrans.mono_iff_mono_app f).2 fun L => (mono_iff_injective _).2
    fun x y h => Subtype.ext (congrArg (fun z => z.1) h :)
  exact (isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange f)).comp (hf ▸ hι)

/-- The closed manifolds of width one are weakly equivalent to those of some positive width. -/
theorem isWeakEquivalence_wide_union (M : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((ofLE fun h => ⟨1, one_pos, h⟩ :
      (wide n d 1).bord ⟶ (union (wide n d)).bord).app M).app K) :=
  isWeakEquivalence_ofLE_union (C := wide n d)
    (fun τ hw' hw h => ⟨h.1.stretch τ, h.2.stretch hw'.le hw⟩) M K

/-- The manifolds with boundary of width one are weakly equivalent to those of some positive
width. -/
theorem isWeakEquivalence_wideBoundary_union (M : SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((ofLE fun h => ⟨1, one_pos, h⟩ :
      (wideBoundary n d 1).bord ⟶ (union (wideBoundary n d)).bord).app M).app K) :=
  isWeakEquivalence_ofLE_union (C := wideBoundary n d)
    (fun _ hw' hw h => CutData.HasWideBoundary.stretch h hw'.le hw) M K

end CutCondition

end

end HigherBord
