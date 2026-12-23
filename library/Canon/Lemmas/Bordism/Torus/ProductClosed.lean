import Canon.Lemmas.Bordism.Torus.ProductSpheres
import Canon.Lemmas.Bordism.Torus.StructuredRegular

/-!
# Products of spheres as closed 1-morphisms

On a product of spheres times a line the pairs of functions `(s, t)`, `t` the coordinate of the
line, give cells.  If `s` takes all its values strictly between the two intervals the cell is the
product as a closed 1-morphism, and it does not depend on `s` and on the intervals up to paths.

## Main definitions

* `HigherBord.Torus.lineFun`: the functions `(s, t)`.
* `HigherBord.Torus.Between`: all values of `s` lie between the two intervals.
* `HigherBord.Torus.ClosedInvertible Z a`: these closed 1-morphisms have invertible values.

## Main results

* `HigherBord.Torus.fits_lineFun`: cuts at regular values of `s` fit.
* `HigherBord.Torus.piZero_mk_cell_between`: independence of the cutting data.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord.Torus

variable {ι : Type} {a : ι → ℕ}

/-- The ambient space of a product of spheres and a line. -/
abbrev LineSpace (a : ι → ℕ) : Type := ((i : ι) → Fin (a i + 1) → ℝ) × ℝ

/-- A function and the coordinate of the line. -/
def lineFun (s : LineSpace a → ℝ) (v : LineSpace a) : Fin (1 + 1) → ℝ :=
  ![s v, v.2]

/-- The values of a function on the product of the spheres and the line lie strictly between the
two intervals of the first direction. -/
def Between (s : LineSpace a → ℝ) (I : Cuts 1 0) : Prop :=
  ∀ v ∈ sphereProd a ×ˢ (univ : Set ℝ), I.right 0 0 < s v ∧ s v < I.left 0 (1 : Fin 2)

variable [Fintype ι]

/-- The functions are smooth. -/
theorem contDiff_lineFun {s : LineSpace a → ℝ} (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (lineFun s) :=
  contDiff_pi.2 (Fin.forall_fin_two.2 ⟨hs, contDiff_snd⟩)

/-- The derivative of the functions. -/
theorem fderiv_lineFun_apply {s : LineSpace a → ℝ} {v : LineSpace a}
    (hs : DifferentiableAt ℝ s v) (u : LineSpace a) :
    fderiv ℝ (lineFun s) v u = ![fderiv ℝ s v u, u.2] := by
  have h := hasFDerivAt_pi.2 (Fin.forall_fin_two.2
    ⟨(show HasFDerivAt (fun x => lineFun s x 0) (fderiv ℝ s v) v from hs.hasFDerivAt),
      (show HasFDerivAt (fun x : LineSpace a => lineFun s x 1)
        (ContinuousLinearMap.snd ℝ _ ℝ) v from hasFDerivAt_snd)⟩ :
      ∀ i : Fin (1 + 1), HasFDerivAt (fun x => lineFun s x i)
        ((![fderiv ℝ s v, ContinuousLinearMap.snd ℝ _ ℝ] :
          Fin (1 + 1) → LineSpace a →L[ℝ] ℝ) i) v)
  rw [show fderiv ℝ (lineFun s) v = _ from h.fderiv]
  funext i
  fin_cases i <;> rfl

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n p q : ℕ}

/-- The line directions are tangent. -/
theorem line_mem_tangentSpace {N : StructuredSubset F E n (LineSpace a)}
    (hN : N.carrier = sphereProd a ×ˢ univ) {v : LineSpace a} (hv : v ∈ N.carrier) (w : ℝ) :
    ((0, w) : LineSpace a) ∈ tangentSpace N.carrier v := by
  rw [hN] at hv ⊢
  exact (mem_tangentSpace_sphereProd hv.1).2 fun k => Finset.sum_eq_zero fun _ _ => mul_zero _

/-- Cuts at regular values fit. -/
theorem fits_lineFun (N : StructuredSubset F E n (LineSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) {s : LineSpace a → ℝ} (hs : ContDiff ℝ ∞ s)
    (I : Cuts p q) (hI : ∀ j, ∀ v ∈ N.carrier, I.left 0 j ≤ s v → s v ≤ I.right 0 j →
      ∃ u ∈ tangentSpace N.carrier v, u.2 = 0 ∧ fderiv ℝ s v u ≠ 0) :
    N.Fits (lineFun s) I := by
  refine ⟨⟨sphereProd a ×ˢ Icc (I.left 1 0) (I.right 1 (Fin.last _)),
    fun v hv => hN ▸ ⟨hv.1, mem_univ _⟩, (isCompact_sphereProd _).prod isCompact_Icc,
    fun v hv hv' => ⟨(hN ▸ hv : v ∈ sphereProd a ×ˢ univ).1, (hv' 1).1.le, (hv' 1).2.le⟩⟩,
    fun i j v hv _ hlo hhi w => ?_⟩
  have hd := fderiv_lineFun_apply (hs.differentiable (by simp) v)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    rcases i with ⟨_ | _ | i, hi⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
  · obtain ⟨u, hu, hu2, hne⟩ := hI j v hv hlo hhi
    refine ⟨((w 0 - fderiv ℝ s v (0, w 1)) / fderiv ℝ s v u) • u + (0, w 1),
      Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (line_mem_tangentSpace hN hv _),
      fun i' _ => ?_⟩
    rw [hd, map_add, map_smul]
    obtain rfl | rfl : i' = 0 ∨ i' = 1 := by
      rcases i' with ⟨_ | _ | i', hi⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
    · show (_ / fderiv ℝ s v u) • fderiv ℝ s v u + fderiv ℝ s v (0, w 1) = w 0
      rw [smul_eq_mul, div_mul_cancel₀ _ hne, sub_add_cancel]
    · show _ • u.2 + w 1 = w 1
      rw [hu2, smul_zero, zero_add]
  · refine ⟨(0, w 1), line_mem_tangentSpace hN hv _, fun i' hi' => ?_⟩
    obtain rfl : i' = 1 := le_antisymm (Fin.le_last i') hi'
    rw [hd]
    rfl

/-- Data with all values between the intervals fit. -/
theorem Between.fits (N : StructuredSubset F E n (LineSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) {s : LineSpace a → ℝ} (hs : ContDiff ℝ ∞ s)
    {I : Cuts 1 0} (hI : Between s I) : N.Fits (lineFun s) I := by
  refine fits_lineFun N hN hs I fun j v hv hlo hhi => absurd hlo ?_
  obtain ⟨h0, h1⟩ := hI v (hN ▸ hv)
  obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
    rcases j with ⟨_ | _ | j, hj⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
  · exact absurd hhi (not_le.2 h0)
  · exact not_le.2 h1

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Independence of the cutting data**: functions with all values between the intervals give
cells in one path component. -/
theorem piZero_mk_cell_between (N : StructuredSubset F E n (LineSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) {s s' : LineSpace a → ℝ} (hs : ContDiff ℝ ∞ s)
    (hs' : ContDiff ℝ ∞ s') {I I' : Cuts 1 0} (hI : Between s I) (hI' : Between s' I') :
    SSet.π₀.mk (N.cell (lineFun s) (contDiff_lineFun hs) I (hI.fits N hN hs)) =
      SSet.π₀.mk (N.cell (lineFun s') (contDiff_lineFun hs') I' (hI'.fits N hN hs')) := by
  let f : LineSpace a × ℝ → Fin (1 + 1) → ℝ := fun z =>
    lineFun (fun v => (1 - z.2) * s v + z.2 * s' v) z.1
  have hf : ContDiff ℝ ∞ f := contDiff_pi.2 (Fin.forall_fin_two.2
    ⟨((contDiff_const.sub contDiff_snd).mul (hs.comp contDiff_fst)).add
      (contDiff_snd.mul (hs'.comp contDiff_fst)), contDiff_snd.comp contDiff_fst⟩)
  have hsp : ∀ p : ℝ, ContDiff ℝ ∞ fun v => (1 - p) * s v + p * s' v := fun p =>
    (contDiff_const.mul hs).add (contDiff_const.mul hs')
  have hb : ∀ p : Icc (0 : ℝ) 1,
      Between (fun v => (1 - p.1) * s v + p.1 * s' v) (Cuts.lerp I I' p) := fun p v hv => by
    obtain ⟨h0, h1⟩ := hI v hv
    obtain ⟨h0', h1'⟩ := hI' v hv
    change (1 - p.1) * I.right 0 0 + p.1 * I'.right 0 0 < _ ∧
      _ < (1 - p.1) * I.left 0 (1 : Fin 2) + p.1 * I'.left 0 (1 : Fin 2)
    rcases p.2.2.eq_or_lt with hp | hp
    · rw [hp]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      exact ⟨h0', h1'⟩
    constructor <;> dsimp only
    · linarith [mul_lt_mul_of_pos_left h0 (sub_pos.2 hp), mul_le_mul_of_nonneg_left h0'.le p.2.1]
    · linarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 hp), mul_le_mul_of_nonneg_left h1'.le p.2.1]
  let A := min (I.left 1 0) (I'.left 1 0)
  let B := max (I.right 1 (Fin.last _)) (I'.right 1 (Fin.last _))
  have hfh : N.FitsHomotopy f I I' := by
    refine ⟨⟨sphereProd a ×ˢ Icc A B, fun v hv => hN ▸ ⟨hv.1, mem_univ _⟩,
      (isCompact_sphereProd _).prod isCompact_Icc, fun p v hv hv' =>
        ⟨(hN ▸ hv : v ∈ sphereProd a ×ˢ univ).1, ?_⟩⟩, fun p => ((hb p).fits N hN (hsp p)).2⟩
    obtain ⟨hl, hr⟩ := hv' 1
    change (1 - p.1) * I.left 1 0 + p.1 * I'.left 1 0 < v.2 at hl
    change v.2 < (1 - p.1) * I.right 1 (Fin.last _) + p.1 * I'.right 1 (Fin.last _) at hr
    have := min_le_left (I.left 1 0) (I'.left 1 0)
    have := min_le_right (I.left 1 0) (I'.left 1 0)
    have := le_max_left (I.right 1 (Fin.last _)) (I'.right 1 (Fin.last _))
    have := le_max_right (I.right 1 (Fin.last _)) (I'.right 1 (Fin.last _))
    constructor <;> nlinarith [p.2.1, p.2.2]
  have h := N.piZero_mk_cell_eq_of_homotopy hf hfh
  have e₀ : (fun v => f (v, 0)) = lineFun s := by funext v; simp [f, lineFun]
  have e₁ : (fun v => f (v, 1)) = lineFun s' := by funext v; simp [f, lineFun]
  rwa [N.cell_congr _ (hI.fits N hN hs) e₀ rfl, N.cell_congr _ (hI'.fits N hN hs') e₁ rfl] at h

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}

/-- The products of the spheres of dimensions `a`, as closed 1-morphisms with any structure, have
invertible values. -/
def ClosedInvertible (Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj) (a : ι → ℕ) :
    Prop :=
  ∀ (N : StructuredSubset F E n (LineSpace a)) (hN : N.carrier = sphereProd a ×ˢ univ)
    (s : LineSpace a → ℝ) (hs : ContDiff ℝ ∞ s) (I : Cuts 1 0) (hI : Between s I),
    InvHor C Z (N.cell (lineFun s) (contDiff_lineFun hs) I (hI.fits N hN hs))

end HigherBord.Torus
