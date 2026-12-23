import Canon.CobordismProgram.Retract.Proofs.Double.Homotopy
import Canon.CobordismProgram.Wall.Proofs.Folded.Flatten
import Canon.CobordismSingularities.Test.Proofs.Defs
import Canon.CobordismSingularities.Test.Proofs.FlattenFrame

/-!
# Flattening a framed bordism with free boundary along its boundary

The first coordinate `y` of a framed bordism with free boundary is pulled back along a path from
the identity to an odd map which vanishes for `|y| ≤ 2`, is the identity for `3 ≤ |y|` and is
singular only where it vanishes.  The frame is lifted so that exact collars stay exact along the
whole path and the bordism at its end has an exact collar of width one.  The construction is
natural in all structure maps.

## Main definitions

* `CobordismSingularities.Test.flattenTuple w p`: the flattened tuple at given weights.
* `CobordismSingularities.Test.flattenPairing n d M K`: the homotopy from the identity to the
  flattened tuples, a pairing with the interval.
* `CobordismSingularities.Test.flattenMap n d`: its end, a map of `Γ`-objects.

## Main results

* `CobordismSingularities.Test.isCollared_flattenGraph_one`: the end has exact collars.
* `CobordismSingularities.Test.IsCollared.flattenGraph`: exact collars are kept all along.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle
  HigherBord

namespace CobordismSingularities.Test

open CobordismProgram CobordismProgram.Fold
open CobordismProgram.Folded (flatten contDiff_flatten flatten_apply_zero
  flatten_of_abs_le flatten_of_three_le le_deriv_flatten deriv_flatten_of_abs_lt)
open CobordismProgram.Retract (doubleHalfSpace weightTime contDiff_weightTime weightTime_mem_Icc
  weightTime_eq_stepTime interWeight vecCoord_frame_of_wall pairwise_disjoint_support)
open scoped ContDiff

noncomputable section

variable {n d l l' r m : ℕ} {k : Fin d → ℕ} {τ : (Fin (l + 1) → ℝ) → ℝ}

/-- The flattened first coordinate at the time `τ`, the coordinate itself at the time zero. -/
def flatFold (τ : (Fin (l + 1) → ℝ) → ℝ) (s : ExtSimplex l) (y : ℝ) : ℝ :=
  flatten (τ s.1) y

/-- The rate of the flattening. -/
def flatRate (τ : (Fin (l + 1) → ℝ) → ℝ) (s : ExtSimplex l) (y : ℝ) : ℝ :=
  deriv (flatten (τ s.1)) y

/-- The flattening keeps the half-line. -/
theorem flatFold_nonneg (hτ : ∀ s, τ s ∈ Set.Icc (0 : ℝ) 1) (s : ExtSimplex l) {y : ℝ}
    (hy : 0 ≤ y) : 0 ≤ flatFold τ s y :=
  mul_nonneg hy (sub_nonneg.2 (mul_le_one₀ (hτ s.1).2
    (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (sub_le_self _ (Real.smoothTransition.nonneg _))))

/-- The rate of the flattening is positive, or the flattened coordinate is zero. -/
theorem flatRate_pos_or (hτ : ∀ s, τ s ∈ Set.Icc (0 : ℝ) 1) (s : ExtSimplex l) (y : ℝ) :
    0 < flatRate τ s y ∨ (flatRate τ s y = 0 ∧ flatFold τ s y = 0) := by
  have hle : 0 ≤ flatRate τ s y :=
    le_trans (add_nonneg (sub_nonneg.2 (hτ s.1).2)
      (mul_nonneg (hτ s.1).1 (Real.smoothTransition.nonneg _)))
      (le_deriv_flatten ⟨τ s.1, hτ s.1⟩ y)
  exact hle.lt_or_eq.imp_right fun h =>
    ⟨h.symm, Folded.flatten_eq_zero_of_deriv_eq_zero ⟨τ s.1, hτ s.1⟩ h.symm⟩

/-- Within the radius `2` the flattening is linear. -/
theorem flatFold_of_abs_le (τ : (Fin (l + 1) → ℝ) → ℝ) (s : ExtSimplex l) {y : ℝ}
    (hy : |y| ≤ 2) : flatFold τ s y = (1 - τ s.1) * y :=
  flatten_of_abs_le hy

/-- Within the radius `2` the rate is constant. -/
theorem flatRate_of_abs_lt (τ : (Fin (l + 1) → ℝ) → ℝ) (s : ExtSimplex l) {y : ℝ}
    (hy : |y| < 2) : flatRate τ s y = 1 - τ s.1 :=
  deriv_flatten_of_abs_lt _ hy

/-- The frames lifted along the flattening, over the flattened point. -/
def flatFoldGraph (τ : (Fin (l + 1) → ℝ) → ℝ) (G : Set (FrGraph n d l)) : Set (FrGraph n d l) :=
  {z | ∃ e : Fin (n + 1) → (ℕ → ℝ) × (Fin d → ℝ),
    (∀ i, frameTriple (pushPt (flatFold τ) z.1.1) (e i) i ∈ G) ∧
      z.1.2 = ∑ i, frameCoord z i • flatVec (coordInf d) (unitInf d)
        (flatRate τ z.1.1.2.2 (z.1.1.1 0)) (flatFold τ z.1.1.2.2 (z.1.1.1 0)) e i}

/-- The lift commutes with the inclusion of `ℝ^(r+1)` in `ℝ^∞`. -/
theorem extendZeroProd_sum_flatVec (a : Fin (n + 1) → ℝ) (c y : ℝ)
    (e : Fin (n + 1) → (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    extendZeroProd (r + 1) d (∑ i, a i • flatVec (vecCoord r d) (vecUnit r d) c y e i) =
      ∑ i, a i • flatVec (coordInf d) (unitInf d) c y
        (fun j => extendZeroProd (r + 1) d (e j)) i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_flatVec (h := vecCoord r d) (v₀ := vecUnit r d) (g := coordInf d)
    (w₀ := unitInf d) (extendZeroProd (r + 1) d)
    (fun u => by simp [coordInf, vecCoord, extendZeroProd, extendZero]) ?_]
  refine Prod.ext ?_ rfl
  show extendZero (r + 1) (Pi.single 0 1) = Pi.single 0 1
  rw [Pi.single, extendZero_update,
    show extendZero (r + 1) (0 : Fin (r + 1) → ℝ) = 0 from funext fun i => by simp [extendZero]]
  rfl

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l)

/-- The flattened graph of a framed family consists of the combinations of the lifts of its frames
over the flattened points. -/
theorem mem_flatFoldGraph_graphInf_iff (z : FrGraph n d l) :
    z ∈ flatFoldGraph τ σ.graphInf ↔ ∃ (x : Total (r + 1) d l)
      (hx : (Function.update x.1 0 (flatFold τ x.2.2 (x.1 0)), x.2) ∈ σ.M),
      z.1.1 = x.toInf ∧ z.1.2 = extendZeroProd (r + 1) d (∑ i, frameCoord z i •
        flatVec (vecCoord r d) (vecUnit r d) (flatRate τ x.2.2 (x.1 0))
          (flatFold τ x.2.2 (x.1 0)) (frame σ ⟨_, hx⟩) i) := by
  have hframe : ∀ (p : TotalInf d l) (u : (ℕ → ℝ) × (Fin d → ℝ)) (i : Fin (n + 1)),
      frameTriple p u i ∈ σ.graphInf ↔
        ∃ x : σ.M, p = x.1.toInf ∧ u = extendZeroProd (r + 1) d (frame σ x i) := fun p u i => by
    rw [mem_graphInf_iff]
    simp [frameTriple]
  constructor
  · rintro ⟨e, he, hz⟩
    simp only [hframe] at he
    choose y hy hye using he
    have hys : ∀ i, y i = y 0 := fun i => by
      have h := (hy i).symm.trans (hy 0)
      exact Subtype.ext (Prod.ext (extendZero_injective _ (congrArg Prod.fst h))
        (congrArg (fun p => p.2) h :))
    let x : Total (r + 1) d l := (Function.update (y 0).1.1 0 (z.1.1.1 0), (y 0).1.2)
    have h2 : z.1.1.2 = (y 0).1.2 := congrArg (fun p : TotalInf d l => p.2) (hy 0)
    have h1 : Function.update z.1.1.1 0 (flatFold τ z.1.1.2.2 (z.1.1.1 0)) =
        extendZero _ (y 0).1.1 :=
      congrArg Prod.fst (hy 0)
    have hxz : z.1.1 = x.toInf := by
      refine Prod.ext ?_ h2
      show z.1.1.1 = extendZero (r + 1) (Function.update _ 0 _)
      rw [extendZero_update, ← h1, Function.update_idem, Function.update_eq_self]
    have hx0 : x.1 0 = z.1.1.1 0 := by simp [x]
    have hxy : (Function.update x.1 0 (flatFold τ x.2.2 (x.1 0)), x.2) = (y 0).1 := by
      refine Prod.ext ?_ rfl
      refine extendZero_injective _ ?_
      rw [hx0]
      show extendZero (r + 1) (Function.update (Function.update (y 0).1.1 0 (z.1.1.1 0)) 0
        (flatFold τ (y 0).1.2.2 (z.1.1.1 0))) = _
      rw [Function.update_idem, extendZero_update, ← h1, Function.update_idem, ← h2]
    refine ⟨x, hxy ▸ (y 0).2, hxz, ?_⟩
    have hfr : (⟨_, hxy ▸ (y 0).2⟩ : σ.M) = y 0 := Subtype.ext hxy
    rw [hz, hfr, hx0, show x.2.2 = z.1.1.2.2 from (congrArg Prod.snd h2).symm,
      extendZeroProd_sum_flatVec]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (congrArg (fun e => flatVec _ _ _ _ e i)
      (funext fun j => (hye j).trans (by rw [hys j])))
  · rintro ⟨x, hx, hxz, hz⟩
    refine ⟨fun i => extendZeroProd (r + 1) d (frame σ ⟨_, hx⟩ i), fun i => (hframe _ _ _).2
      ⟨⟨_, hx⟩, ?_, rfl⟩, ?_⟩
    · rw [hxz]
      refine Prod.ext ?_ rfl
      show Function.update (extendZero (r + 1) x.1) 0 _ = extendZero (r + 1) _
      rw [extendZero_update]
      simp [Total.toInf, extendZero]
    · rw [hz, extendZeroProd_sum_flatVec, hxz]
      simp [Total.toInf, extendZero]

/-- A framed family crossing the hyperplane transversally, inward framed, pulled back along the
flattening, is such a family. -/
theorem exists_strSimplex_flatFold (htr : GraphInf.IsTransverse σ.I σ.graphInf)
    (hin : GraphInf.IsInwardFramed σ.graphInf) (hτ : ContDiff ℝ ∞ τ)
    (hτ01 : ∀ s, τ s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ρ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l,
      ρ.I = σ.I ∧ ρ.graphInf = flatFoldGraph τ σ.graphInf ∧
        GraphInf.IsTransverse σ.I ρ.graphInf ∧ GraphInf.IsInwardFramed ρ.graphInf := by
  let X : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ := fun q => flatten (τ q.2.2) q.1
  have hX' : ContDiff ℝ ∞ X :=
    contDiff_flatten.comp (contDiff_fst.prodMk (hτ.comp (contDiff_snd.comp contDiff_snd)))
  have hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ Set.univ) := hX'.contDiffOn
  have hdiff : Differentiable ℝ X := hX'.differentiable (by simp)
  have hpt : ∀ x : Total (r + 1) d l,
      foldPoint X x = (Function.update x.1 0 (flatFold τ x.2.2 (x.1 0)), x.2) := foldPoint_eq X
  have hc : ∀ x : Total (r + 1) d l, multiplier X x = flatRate τ x.2.2 (x.1 0) := fun x => by
    have h := (hdiff (x.1 0, x.2.1, x.2.2.1)).hasFDerivAt.comp_hasDerivAt (x.1 0)
      ((hasDerivAt_id (x.1 0)).prodMk (hasDerivAt_const (x.1 0) (x.2.1, x.2.2.1)))
    exact h.deriv.symm
  have hs : ∀ (x : Total (r + 1) d l) w, slope X x w = 0 := fun x w => by
    show fderiv ℝ X (x.1 0, x.2.1, x.2.2.1) (0, w, 0) = 0
    have h1 : HasDerivAt (fun a : ℝ => (x.1 0, x.2.1 + a • w, x.2.2.1)) (0, w, 0) 0 :=
      (hasDerivAt_const _ _).prodMk
        ((((hasDerivAt_id (0 : ℝ)).smul_const w).const_add _).congr_deriv (by simp) |>.prodMk
          (hasDerivAt_const _ _))
    have h := (hdiff (x.1 0, x.2.1 + (0 : ℝ) • w, x.2.2.1)).hasFDerivAt.comp_hasDerivAt 0 h1
    have h' := h.unique (hasDerivAt_const (0 : ℝ) (X (x.1 0, x.2.1, x.2.2.1)))
    simpa using h'
  have hvert : ∀ (x : Total (r + 1) d l) u,
      vertMap X x u = foldVec (vecCoord r d) (vecUnit r d) (flatRate τ x.2.2 (x.1 0)) u :=
    fun x u => by
      rw [show vertMap X x u = shear X x
        (foldVec (vecCoord r d) (vecUnit r d) (multiplier X x) u) from rfl, shear_apply, hs,
        zero_smul, add_zero, hc]
  have hbd : Bornology.IsBounded (Prod.fst '' (foldPoint X ⁻¹' σ.M)) := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨R + 3, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h := hR _ ⟨_, hx, rfl⟩
    rw [hpt] at h
    have hR0 : 0 ≤ R := (norm_nonneg _).trans h
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have hi := (norm_le_pi_norm _ i).trans h
    simp only [Real.norm_eq_abs] at hi ⊢
    rcases eq_or_ne i 0 with rfl | hne
    · rcases le_or_gt 3 |x.1 0| with h3 | h3
      · rw [Function.update_self, flatFold, flatten_of_three_le h3] at hi
        linarith
      · linarith
    · rw [Function.update_of_ne hne] at hi
      linarith
  let p : ↥(foldPoint X ⁻¹' σ.M) → σ.M := fun x =>
    ⟨(Function.update x.1.1 0 (flatFold τ x.1.2.2 (x.1.1 0)), x.1.2), hpt x.1 ▸ x.2⟩
  have hok : ∀ x, IsFlatOK (vecCoord r d) (flatRate τ x.1.2.2 (x.1.1 0))
      (flatFold τ x.1.2.2 (x.1.1 0)) (frame σ (p x)) := fun x =>
    ⟨(flatRate_pos_or hτ01 x.1.2.2 (x.1.1 0)).elim le_of_lt fun h => h.1.ge,
      fun h => (vecCoord_frame_of_wall σ hin (p x) (by simp [p, h])).2, fun h => by
        have h0 := ((flatRate_pos_or hτ01 x.1.2.2 (x.1.1 0)).resolve_left h.not_gt).2
        exact ⟨h0, (vecCoord_frame_of_wall σ hin (p x) (by simp [p, h0])).1⟩⟩
  -- the cuts of the critical points, which lie over the hyperplane
  have hcutvec : ∀ (i : Fin d) (j : Fin (k i + 1)) (q : σ.M), q.1.1 0 = 0 →
      (σ.I i).a j q.1.2.2 ≤ q.1.2.1 i → q.1.2.1 i ≤ (σ.I i).b j q.1.2.2 →
      ∃ u ∈ verticalSpace σ.M q.1, (∀ j', i ≤ j' → u.2 j' = 0) ∧ u.1 0 ≠ 0 := by
    intro i j q h0 h1 h2
    obtain ⟨_, ⟨q', rfl⟩, hqx, hne, hzero⟩ := htr.2 i j
      ((q.1.toInf, 0), TotalSpace.mk' _ PUnit.unit 0)
      ((mem_graphInf_iff σ _).2 ⟨q, rfl, by simp⟩)
      (by simpa [Total.toInf, extendZero] using h0) h1 h2
    have hq : q'.1.1 = q.1 := Prod.ext (extendZero_injective _ (congrArg Prod.fst hqx))
      (congrArg (fun y : TotalInf d l => y.2) hqx :)
    exact ⟨q'.1.2, hq ▸ q'.2.2, hzero, by simpa [extendZero] using hne⟩
  have hcross : ∀ x ∈ foldPoint X ⁻¹' σ.M, multiplier X x ≠ 0 ∨
      ∃ u ∈ verticalSpace σ.M (foldPoint X x), u.1 0 ≠ slope X x u.2 := fun x hx =>
    (flatRate_pos_or hτ01 x.2.2 (x.1 0)).imp (fun h => by rw [hc]; exact h.ne') fun h =>
      ⟨frame σ (p ⟨x, hx⟩) (Fin.last n), by rw [hpt]; exact frame_mem σ (p ⟨x, hx⟩) (Fin.last n),
        by
          rw [hs]
          simpa [vecCoord] using
            (vecCoord_frame_of_wall σ hin (p ⟨x, hx⟩) (by simp [p, h.2])).2.ne'⟩
  have hcut : ∀ i j, ∀ x ∈ foldPoint X ⁻¹' σ.M, (σ.I i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (σ.I i).b j x.2.2 → multiplier X x ≠ 0 ∨
      ∃ u ∈ verticalSpace σ.M (foldPoint X x),
        (∀ j', i ≤ j' → u.2 j' = 0) ∧ u.1 0 ≠ slope X x u.2 := fun i j x hx h1 h2 =>
    (flatRate_pos_or hτ01 x.2.2 (x.1 0)).imp (fun h => by rw [hc]; exact h.ne') fun h => by
      obtain ⟨u, hu, hzero, hne⟩ := hcutvec i j (p ⟨x, hx⟩) (by simp [p, h.2]) h1 h2
      exact ⟨u, (hpt x).symm ▸ hu, hzero, by rwa [hs]⟩
  let τ₀ := Fold.preimage σ.toPBordSimplex isOpen_univ hX (fun _ _ => trivial) hbd hcross hcut
  have hmem : ∀ (x : τ₀.M) (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)),
      foldVec (vecCoord r d) (vecUnit r d) (flatRate τ x.1.2.2 (x.1.1 0)) u ∈
        verticalSpace σ.M (p x).1 → u ∈ verticalSpace τ₀.M x.1 := fun x u hu =>
    (mem_verticalSpace_foldPoint_preimage σ.toPBordSimplex isOpen_univ hX (fun _ _ => trivial)
      x.2 (hcross _ x.2) u).2 (by rw [hvert, hpt]; exact hu)
  have hy : Continuous fun x : τ₀.M => x.1.1 0 :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)
  have hsτ : Continuous fun x : τ₀.M => τ x.1.2.2.1 :=
    hτ.continuous.comp (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have hφ : Continuous fun x : τ₀.M => flatFold τ x.1.2.2 (x.1.1 0) :=
    contDiff_flatten.continuous.comp (hy.prodMk hsτ)
  have hp : Continuous p :=
    Continuous.subtype_mk (((continuous_fst.comp continuous_subtype_val).update 0 hφ).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  have hrate : Continuous fun x : τ₀.M => flatRate τ x.1.2.2 (x.1.1 0) := by
    refine Continuous.congr ?_ fun x => hc x.1
    refine (((hX'.continuous_fderiv (by simp)).comp ?_).clm_apply continuous_const)
    exact hy.prodMk ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  obtain ⟨ρ, hρ, hG⟩ := exists_strSimplex_frame τ₀
    (fun x => flatVec (vecCoord r d) (vecUnit r d) (flatRate τ x.1.2.2 (x.1.1 0))
      (flatFold τ x.1.2.2 (x.1.1 0)) (frame σ (p x)))
    (continuous_pi fun i => continuous_flatVec
      (vecCoord r d).continuous_of_finiteDimensional hrate hφ ((continuous_frame σ).comp hp) hok i)
    (fun x i => hmem x _ (foldVec_flatVec_mem (vecCoord_vecUnit r d) (hok x) (frame_mem σ (p x)) i))
    fun x => linearIndependent_flatVec (vecCoord_vecUnit r d) (linearIndependent_frame σ (p x))
      (hok x)
  have hI : ρ.I = σ.I := hρ.symm ▸ rfl
  have hflat : ρ.graphInf = flatFoldGraph τ σ.graphInf := by
    rw [hG]
    ext z
    rw [mem_flatFoldGraph_graphInf_iff]
    exact ⟨fun ⟨x, h1, h2⟩ => ⟨x.1, hpt x.1 ▸ x.2, h1, h2⟩,
      fun ⟨x, hx, h1, h2⟩ => ⟨⟨x, show foldPoint X x ∈ σ.M from (hpt x).symm ▸ hx⟩, h1, h2⟩⟩
  -- over the hyperplane nothing moves, and vectors crossing it lift to such vectors
  have hwall : ∀ z ∈ ρ.graphInf, z.1.1.1 0 = 0 →
      ∃ x : τ₀.M, z.1.1 = x.1.toInf ∧ x.1.1 0 = 0 ∧ (p x).1 = x.1 ∧
        flatRate τ x.1.2.2 (x.1.1 0) = 1 - τ x.1.2.2.1 ∧ flatFold τ x.1.2.2 (x.1.1 0) = 0 ∧
        z.1.2 = extendZeroProd (r + 1) d (∑ i, frameCoord z i •
          flatVec (vecCoord r d) (vecUnit r d) (flatRate τ x.1.2.2 (x.1.1 0))
            (flatFold τ x.1.2.2 (x.1.1 0)) (frame σ (p x)) i) := by
    intro z hz h0
    rw [hG] at hz
    obtain ⟨x, h1, h2⟩ := hz
    have hx0 : x.1.1 0 = 0 := by
      rw [h1] at h0
      simpa [Total.toInf, extendZero] using h0
    have hz0 : flatFold τ x.1.2.2 (x.1.1 0) = 0 := by rw [flatFold, hx0, flatten_apply_zero]
    refine ⟨x, h1, hx0, Prod.ext ?_ rfl, flatRate_of_abs_lt τ _ (by simp [hx0]), hz0, h2⟩
    show Function.update x.1.1 0 _ = x.1.1
    rw [hz0, ← hx0, Function.update_eq_self]
  have hsolve : ∀ (x : τ₀.M),
      ∀ u ∈ verticalSpace σ.M (p x).1, u.1 0 ≠ 0 →
      ∃ z' ∈ ρ.graphInf, z'.1.1 = x.1.toInf ∧ z'.1.2.1 0 ≠ 0 ∧
        ∀ j, u.2 j = 0 → z'.1.2.2 j = 0 := by
    intro x u hu hne
    have hxρ : x.1 ∈ ρ.M := by
      rw [hρ]
      exact x.2
    obtain ⟨w, hw0, hwt, hwv⟩ : ∃ w : (Fin (r + 1) → ℝ) × (Fin d → ℝ), w.1 0 ≠ 0 ∧
        (∀ j, u.2 j = 0 → w.2 j = 0) ∧
        foldVec (vecCoord r d) (vecUnit r d) (flatRate τ x.1.2.2 (x.1.1 0)) w ∈
          verticalSpace σ.M (p x).1 := by
      by_cases hc0 : flatRate τ x.1.2.2 (x.1.1 0) = 0
      · refine ⟨vecUnit r d, by simp [vecUnit], fun _ _ => by simp [vecUnit], ?_⟩
        simp [foldVec, hc0, vecCoord_vecUnit]
      · refine ⟨foldVec (vecCoord r d) (vecUnit r d) (flatRate τ x.1.2.2 (x.1.1 0))⁻¹ u, ?_,
          fun j hj => ?_, ?_⟩
        · have h : (foldVec (vecCoord r d) (vecUnit r d) (flatRate τ x.1.2.2 (x.1.1 0))⁻¹ u).1 0 =
              (flatRate τ x.1.2.2 (x.1.1 0))⁻¹ * u.1 0 := by
            simp [foldVec, vecCoord, vecUnit]
            ring
          rw [h]
          exact mul_ne_zero (inv_ne_zero hc0) hne
        · simpa [foldVec, vecUnit] using hj
        · have h : foldVec (vecCoord r d) (vecUnit r d) (flatRate τ x.1.2.2 (x.1.1 0))
              (foldVec (vecCoord r d) (vecUnit r d) (flatRate τ x.1.2.2 (x.1.1 0))⁻¹ u) = u := by
            simp only [foldVec, map_add, map_smul, vecCoord_vecUnit, smul_eq_mul, mul_one]
            match_scalars
            · ring
            · field_simp
              ring
          rwa [h]
    refine ⟨_, ⟨⟨(x.1, w), hxρ, ?_⟩, rfl⟩, rfl,
      by simpa [extendZeroProd, extendZero] using hw0, hwt⟩
    rw [hρ]
    exact hmem x w hwv
  refine ⟨ρ, hI, hflat, ⟨fun z hz h0 => ?_, fun i j z hz h0 h1 h2 => ?_⟩, fun z hz h0 => ?_⟩
  · obtain ⟨x, hzx, hx0, hpx, -⟩ := hwall z hz h0
    obtain ⟨z', hz', hp', hne, -⟩ := hsolve x _ (frame_mem σ (p x) (Fin.last n)) (by
      have := (vecCoord_frame_of_wall σ hin (p x) (by rw [hpx, hx0])).2
      simpa [vecCoord] using this.ne')
    exact ⟨z', hz', hp'.trans hzx.symm, hne⟩
  · obtain ⟨x, hzx, hx0, hpx, -⟩ := hwall z hz h0
    rw [hzx] at h1 h2
    obtain ⟨u, hu, hzero, hne⟩ := hcutvec i j (p x) (by rw [hpx, hx0]) h1 h2
    obtain ⟨z', hz', hp', hne', hzero'⟩ := hsolve x u hu hne
    exact ⟨z', hz', hp'.trans hzx.symm, hne', fun i' hi' => hzero' i' (hzero i' hi')⟩
  · obtain ⟨x, -, hx0, hpx, hr, hf, h2⟩ := hwall z hz h0
    obtain ⟨hfi, hfn⟩ := vecCoord_frame_of_wall σ hin (p x) (by rw [hpx, hx0])
    rw [hr, hf] at h2
    have hl := apply_flatVec_last_pos (vecCoord_vecUnit r d) (c := 1 - τ x.1.2.2.1) (y := 0)
      (e := frame σ (p x)) ⟨sub_nonneg.2 (hτ01 _).2, fun _ => hfn, fun _ => ⟨rfl, hfi⟩⟩ hfn
    have hE : ∀ u, (extendZeroProd (r + 1) d u).1 0 = vecCoord r d u := fun u => by
      simp [extendZeroProd, extendZero, vecCoord]
    have hcast : ∀ j : Fin n, vecCoord r d (flatVec (vecCoord r d) (vecUnit r d)
        (1 - τ x.1.2.2.1) 0 (frame σ (p x)) j.castSucc) = 0 := fun j => by
      rw [flatVec_of_apply_eq_zero (hfi _ (Fin.castSucc_lt_last j).ne),
        hfi _ (Fin.castSucc_lt_last j).ne]
    rw [h2, hE, map_sum, Fin.sum_univ_castSucc]
    simp only [map_smul, hcast, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add, sign_mul]
    rw [sign_pos hl, mul_one]
    rfl

omit σ

/-- The part over the half-space of a graph flattened at the time of the weights. -/
def flattenGraph (w : Fin (l + 1) → ℝ) (G : Set (FrGraph n d l)) : Set (FrGraph n d l) :=
  flatFoldGraph (weightTime w) G ∩ doubleHalfSpace n d l

/-- Flattening commutes with the spatial structure maps. -/
theorem preimage_map_flattenGraph (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (G : Set (FrGraph n d l)) :
    GraphInf.map f ⁻¹' flattenGraph w G = flattenGraph (w ∘ f) (GraphInf.map f ⁻¹' G) := by
  have h : ∀ s, weightTime (w ∘ f) s.1 = weightTime w (ExtSimplex.map f s).1 := fun s => by
    rw [weightTime_eq_stepTime, weightTime_eq_stepTime, ExtSimplex.stepTime_map]
  have h₁ : flatFold (weightTime (w ∘ f)) =
      fun s => flatFold (weightTime w) (ExtSimplex.map f s) := by
    funext s y
    simp only [flatFold, h]
  have h₂ : flatRate (weightTime (w ∘ f)) =
      fun s => flatRate (weightTime w) (ExtSimplex.map f s) := by
    funext s y
    simp only [flatRate, h]
  rw [flattenGraph, flattenGraph, flatFoldGraph, flatFoldGraph, h₁, h₂]
  rfl

/-- Flattening only sees the part of a graph over the half-space. -/
theorem flattenGraph_inter_halfSpace (w : Fin (l + 1) → ℝ) (G : Set (FrGraph n d l)) :
    flattenGraph w (G ∩ doubleHalfSpace n d l) = flattenGraph w G := by
  ext z
  refine ⟨fun ⟨⟨e, he, hz⟩, h0⟩ => ⟨⟨e, fun i => (he i).1, hz⟩, h0⟩, fun ⟨⟨e, he, hz⟩, h0⟩ =>
    ⟨⟨e, fun i => ⟨he i, ?_⟩, hz⟩, h0⟩⟩
  show (0 : ℝ) ≤ Function.update z.1.1.1 0 (flatFold (weightTime w) z.1.1.2.2 (z.1.1.1 0)) 0
  rw [Function.update_self]
  exact flatFold_nonneg (weightTime_mem_Icc w) _ h0

/-- Flattening commutes with cutting down to a set of times and parameters. -/
theorem flattenGraph_inter_box (w : Fin (l + 1) → ℝ) (B : Set ((Fin d → ℝ) × ExtSimplex l))
    (G : Set (FrGraph n d l)) :
    flattenGraph w (G ∩ {z | z.1.1.2 ∈ B}) = flattenGraph w G ∩ {z | z.1.1.2 ∈ B} := by
  ext z
  constructor
  · rintro ⟨⟨e, he, hz⟩, h0⟩
    exact ⟨⟨⟨e, fun i => (he i).1, hz⟩, h0⟩, (he 0).2⟩
  · rintro ⟨⟨⟨e, he, hz⟩, h0⟩, hB⟩
    exact ⟨⟨e, fun i => ⟨he i, hB⟩, hz⟩, h0⟩

/-- A point of the flattened graph lies over one of the graph. -/
theorem pushPt_mem_support_of_mem {G : Set (FrGraph n d l)} {z : FrGraph n d l}
    (hz : z ∈ flatFoldGraph τ G) :
    pushPt (flatFold τ) z.1.1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) G :=
  let ⟨e, he, _⟩ := hz
  ⟨frameTriple (pushPt (flatFold τ) z.1.1) (e 0) 0, he 0, rfl⟩

/-- With the weight zero at all vertices nothing is flattened. -/
theorem flattenGraph_zero (p : StableFrBdryTuple n d m k l) (β : Fin m) :
    flattenGraph (fun _ => 0) (p.1.1.2 β) = p.1.1.2 β := by
  obtain ⟨q, -, -, hG⟩ := p.1.2
  obtain ⟨⟨r, hσ⟩, -⟩ := q.2
  obtain ⟨σ₀, -, hσG⟩ := hσ β
  obtain ⟨σ, -, hσ'⟩ := StrSimplex.exists_graphInf_eq (Nat.le_succ r) σ₀
  have hw : ∀ s : ExtSimplex l, weightTime (fun _ => 0) s.1 = 0 := fun s => by
    rw [weightTime_eq_stepTime, ExtSimplex.stepTime_zero]
  rw [hG β, flattenGraph_inter_halfSpace, flattenGraph, ← hσG, ← hσ']
  ext z
  refine and_congr_left fun _ => ?_
  rw [mem_flatFoldGraph_graphInf_iff, mem_graphInf_iff]
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    have hx' : x ∈ σ.M := by
      simpa [flatFold, hw] using hx
    refine ⟨⟨x, hx'⟩, h1, h2.trans ?_⟩
    simp [flatFold, flatRate, hw, flatVec_one, frameCoord]
  · rintro ⟨y, h1, h2⟩
    refine ⟨y.1, by simp [flatFold, hw], h1, h2.trans ?_⟩
    simp [flatFold, flatRate, hw, flatVec_one, frameCoord]

/-- The flattened graphs of a tuple with free boundary form a tuple with free boundary. -/
theorem flattenTuple_property (w : Fin (l + 1) → ℝ) (p : StableFrBdryTuple n d m k l) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l,
      q.1.1 = p.1.1.1 ∧ ∀ β, GraphInf.IsTransverse p.1.1.1 (q.1.2 β) ∧
        GraphInf.IsInwardFramed (q.1.2 β) ∧
        flattenGraph w (p.1.1.2 β) = q.1.2 β ∩ doubleHalfSpace n d l := by
  obtain ⟨q, hI, htr, hG⟩ := p.1.2
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := q.2
  choose σ₀ hσI hσG using hσ
  choose σ hσI' hσG' using fun β => StrSimplex.exists_graphInf_eq (Nat.le_succ r) (σ₀ β)
  have hI₀ : ∀ β, (σ β).I = p.1.1.1 := fun β => (hσI' β).trans ((hσI β).trans hI)
  have hGσ : ∀ β, (σ β).graphInf = q.1.2 β := fun β => (hσG' β).trans (hσG β)
  choose ρ hρI hρG hρtr hρin using fun β => exists_strSimplex_flatFold (σ β)
    (hI₀ β ▸ hGσ β ▸ htr β)
    (fun z hz h0 => p.2 β z (hG β ▸ ⟨hGσ β ▸ hz, h0.ge⟩) h0)
    (contDiff_weightTime w) (weightTime_mem_Icc w)
  refine ⟨⟨(p.1.1.1, fun β => (ρ β).graphInf),
    ⟨r + 1, fun β => ⟨ρ β, (hρI β).trans (hI₀ β), rfl⟩⟩,
    fun β β' hne => ?_⟩, rfl, fun β => ⟨hI₀ β ▸ hρtr β, hρin β, ?_⟩⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
    simp only [hρG, hGσ] at hz hz'
    have h' := pushPt_mem_support_of_mem hz'
    rw [show z'.1.1 = z.1.1 from heq] at h'
    exact Set.disjoint_left.1 (hdisj hne) (pushPt_mem_support_of_mem hz) h'
  · rw [hG β, flattenGraph_inter_halfSpace, flattenGraph, ← hGσ β, ← hρG β]

/-- A tuple of framed bordisms with free boundary flattened at the time of the weights. -/
def flattenTuple (w : Fin (l + 1) → ℝ) (p : StableFrBdryTuple n d m k l) :
    StableFrBdryTuple n d m k l :=
  ⟨⟨(p.1.1.1, fun β => flattenGraph w (p.1.1.2 β)), by
      obtain ⟨q, hI, h⟩ := flattenTuple_property w p
      exact ⟨q, hI, fun β => (h β).1, fun β => (h β).2.2⟩⟩,
    fun β z hz h0 => by
      obtain ⟨q, -, h⟩ := flattenTuple_property w p
      exact (h β).2.1 z ((h β).2.2.le hz).1 h0⟩

/-- Flattening commutes with unions of the parts of a tuple. -/
theorem flattenGraph_iUnion (w : Fin (l + 1) → ℝ) (p : StableFrBdryTuple n d m k l)
    (S : Set (Fin m)) :
    flattenGraph w (⋃ β ∈ S, p.1.1.2 β) = ⋃ β ∈ S, flattenGraph w (p.1.1.2 β) := by
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨e, he, hz⟩, h0⟩
    obtain ⟨β, hβS, hβ⟩ := Set.mem_iUnion₂.1 (he 0)
    refine ⟨β, hβS, ⟨e, fun i => ?_, hz⟩, h0⟩
    obtain ⟨β', -, hβ'⟩ := Set.mem_iUnion₂.1 (he i)
    have hsame : β' = β := by
      by_contra hne
      exact Set.disjoint_left.1 (pairwise_disjoint_support p hne) ⟨_, hβ', rfl⟩ ⟨_, hβ, rfl⟩
    exact hsame ▸ hβ'
  · rintro ⟨β, hβS, ⟨e, he, hz⟩, h0⟩
    exact ⟨⟨e, fun i => Set.mem_iUnion₂.2 ⟨β, hβS, he i⟩, hz⟩, h0⟩

/-- The homotopy from the identity of the framed bordisms with free boundary to the flattening,
as a pairing with the interval. -/
def flattenPairing (n d : ℕ) (M : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFrBdryGamma n d).obj M).obj K ⊗ (Δ[1] : SSet.{0}) ⟶
      ((PBordFrBdryGamma n d).obj M).obj K where
  app L := TypeCat.ofHom fun p => flattenTuple (interWeight p.2) p.1
  naturality L L' f := by
    ext p : 3
    refine Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext rfl rfl) ?_))
    funext β
    exact (preimage_map_flattenGraph f.unop.toOrderHom (interWeight p.2) (p.1.1.1.2 β)).symm

/-- The flattening of the framed bordisms with free boundary, a map of `Γ`-objects. -/
def flattenMap (n d : ℕ) : PBordFrBdryGamma n d ⟶ PBordFrBdryGamma n d where
  app M :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (flattenTuple fun _ => 1)
          naturality := fun L L' f => by
            ext p : 3
            refine Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext rfl rfl) ?_))
            funext β
            exact (preimage_map_flattenGraph f.unop.toOrderHom (fun _ => 1) (p.1.1.2 β)).symm }
      naturality := fun K K' g => by
        ext L p : 4
        refine Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext rfl rfl) ?_))
        funext β
        exact flattenGraph_inter_box (fun _ => 1)
          (boxFamily fun i => (p.1.1.1 i).reindex (g.unop i).toOrderHom) (p.1.1.2 β) }
  naturality M M' f := by
    ext K L p : 6
    refine Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext rfl rfl) ?_))
    funext j
    exact flattenGraph_iUnion (fun _ => 1) p {β | f.hom.toFun β.succ = j.succ}

/-- The homotopy begins at the identity. -/
theorem flattenPairing_zero (M : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ flattenPairing n d M K = 𝟙 _ := by
  ext L p
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext rfl rfl) ?_))
  funext β
  have hw : interWeight (SSet.ι₀.app L p).2 = fun _ => 0 := funext fun _ => Nat.cast_zero
  exact (congrArg (flattenGraph · (p.1.1.2 β)) hw).trans (flattenGraph_zero p β)

/-- The flattening at a tuple. -/
theorem flattenMap_app_apply (M : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (p : (((PBordFrBdryGamma n d).obj M).obj K).obj L) :
    (((flattenMap n d).app M).app K).app L p = flattenTuple (fun _ => 1) p :=
  rfl

/-- The homotopy ends at the flattening. -/
theorem flattenPairing_one (M : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    SSet.ι₁ ≫ flattenPairing n d M K = ((flattenMap n d).app M).app K := by
  ext L p
  refine Eq.trans ?_ (flattenMap_app_apply M K L p).symm
  have hw : interWeight (SSet.ι₁.app L p).2 = fun _ => 1 := funext fun _ => Nat.cast_one
  show flattenTuple (interWeight (SSet.ι₁.app L p).2) p = _
  rw [hw]

/-! ### Frames of a tuple with free boundary -/

/-- Over the point of a triple of a tuple with free boundary there are frames, and the vector is
their combination. -/
theorem exists_frames (p : StableFrBdryTuple n d m k l) (β : Fin m) {z : FrGraph n d l}
    (hz : z ∈ p.1.1.2 β) : ∃ e : Fin (n + 1) → (ℕ → ℝ) × (Fin d → ℝ),
      (∀ i, frameTriple z.1.1 (e i) i ∈ p.1.1.2 β) ∧ z.1.2 = ∑ i, frameCoord z i • e i := by
  obtain ⟨q, -, -, hG⟩ := p.1.2
  obtain ⟨⟨r, hσ⟩, -⟩ := q.2
  obtain ⟨σ, -, hσG⟩ := hσ β
  rw [hG β, ← hσG] at hz ⊢
  obtain ⟨⟨x, h1, h2⟩, h0⟩ := (⟨(mem_graphInf_iff σ z).1 hz.1, hz.2⟩ : _ ∧ z ∈ _)
  refine ⟨fun i => extendZeroProd r d (frame σ x i), fun i =>
    ⟨(mem_graphInf_iff σ _).2 ⟨x, h1, by simp [frameTriple]⟩, h0⟩, ?_⟩
  rw [h2, map_sum]
  simp [frameCoord]

/-- Over a point with frames the graph of a tuple with free boundary consists of their
combinations. -/
theorem mem_iff_of_frames (p : StableFrBdryTuple n d m k l) (β : Fin m) {z : FrGraph n d l}
    {e : Fin (n + 1) → (ℕ → ℝ) × (Fin d → ℝ)}
    (he : ∀ i, frameTriple z.1.1 (e i) i ∈ p.1.1.2 β) :
    z ∈ p.1.1.2 β ↔ z.1.2 = ∑ i, frameCoord z i • e i := by
  obtain ⟨q, -, -, hG⟩ := p.1.2
  obtain ⟨⟨r, hσ⟩, -⟩ := q.2
  obtain ⟨σ, -, hσG⟩ := hσ β
  simp only [hG β, ← hσG, Set.mem_inter_iff, mem_graphInf_iff] at he ⊢
  obtain ⟨⟨x, hx, -⟩, h0⟩ := he 0
  have hx' : ∀ {y : σ.M}, z.1.1 = y.1.toInf → y = x := fun {y} hy => Subtype.ext
    (Prod.ext (extendZero_injective _ (congrArg Prod.fst (hy.symm.trans hx)))
      (congrArg (fun p : TotalInf d l => p.2) (hy.symm.trans hx) :))
  have hee : ∀ i, e i = extendZeroProd r d (frame σ x i) := fun i => by
    obtain ⟨⟨y, hy, hye⟩, -⟩ := he i
    rw [← hx' hy]
    simpa [frameTriple] using hye
  constructor
  · rintro ⟨⟨y, hy, hz⟩, -⟩
    rw [hz, hx' hy, map_sum]
    simp [hee, frameCoord]
  · intro hz
    refine ⟨⟨x, hx, hz.trans ?_⟩, h0⟩
    simp [hee, frameCoord, map_sum]

/-- On the hyperplane the first frames are tangent and the last one points inward. -/
theorem coordInf_frames_of_wall (p : StableFrBdryTuple n d m k l) (β : Fin m)
    {q : TotalInf d l} (h0 : q.1 0 = 0) {e : Fin (n + 1) → (ℕ → ℝ) × (Fin d → ℝ)}
    (he : ∀ i, frameTriple q (e i) i ∈ p.1.1.2 β) :
    (∀ j ≠ Fin.last n, coordInf d (e j) = 0) ∧ 0 < coordInf d (e (Fin.last n)) := by
  have key : ∀ i, SignType.sign ((EuclideanSpace.single i (1 : ℝ)) (Fin.last n)) =
      SignType.sign (coordInf d (e i)) := fun i => by
    simpa [frameTriple, GraphInf.lastCoord, coordInf] using
      p.2 β _ (he i) (by simpa [frameTriple] using h0)
  refine ⟨fun j hj => ?_, ?_⟩
  · have h := key j
    rw [PiLp.single_apply, if_neg (Ne.symm hj), sign_zero] at h
    exact sign_eq_zero_iff.1 h.symm
  · have h := key (Fin.last n)
    rw [PiLp.single_apply, if_pos rfl, sign_one] at h
    exact sign_eq_one_iff.1 h.symm

/-! ### Collars -/

/-- The first coordinate of its unit vector is one. -/
theorem coordInf_unitInf (d : ℕ) : coordInf d (unitInf d) = 1 := by
  simp [coordInf, unitInf]

/-- The coordinates of the triple of the boundary: those of the triple, the last one zero. -/
theorem frameCoord_wallTriple (z : FrGraph n d l) (i : Fin (n + 1)) :
    frameCoord (wallTriple z) i = if i = Fin.last n then 0 else frameCoord z i := by
  show (frameCoord z - EuclideanSpace.single (Fin.last n) (frameCoord z (Fin.last n))) i = _
  by_cases hi : i = Fin.last n
  · subst hi
    simp
  · simp [hi]

/-- The vector of a triple, by its first coordinate and the vector of the boundary under it. -/
theorem vector_eq_wallTriple_add (z : FrGraph n d l) :
    z.1.2 = (wallTriple z).1.2 + z.1.2.1 0 • unitInf d := by
  refine Prod.ext (funext fun j => ?_) (by simp [wallTriple, unitInf])
  rcases eq_or_ne j 0 with rfl | hj
  · simp [wallTriple, unitInf]
  · simp [wallTriple, unitInf, hj]

/-- **The flattened bordisms have exact collars of width one.** -/
theorem isCollared_flattenGraph_one (p : StableFrBdryTuple n d m k l) (β : Fin m) :
    IsCollared p.1.1.1 (flattenGraph (fun _ => 1) (p.1.1.2 β)) := by
  refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun z _ hlt => ?_⟩
  have hw : ∀ s : ExtSimplex l, weightTime (fun _ => 1) s.1 = 1 := fun s => by
    rw [weightTime_eq_stepTime, ExtSimplex.stepTime_one]
  have key : ∀ u : FrGraph n d l, 0 ≤ u.1.1.1 0 → u.1.1.1 0 < 1 →
      (u ∈ flattenGraph (fun _ => 1) (p.1.1.2 β) ↔
        ∃ e : Fin (n + 1) → (ℕ → ℝ) × (Fin d → ℝ),
          (∀ i, frameTriple (Function.update u.1.1.1 0 0, u.1.1.2) (e i) i ∈ p.1.1.2 β) ∧
            u.1.2 = (∑ i : Fin n, frameCoord u i.castSucc • e i.castSucc) +
              frameCoord u (Fin.last n) • unitInf d) := by
    intro u h0 h1
    have hφ : flatFold (weightTime fun _ => 1) u.1.1.2.2 (u.1.1.1 0) = 0 := by
      rw [flatFold_of_abs_le _ _ (abs_le.2 ⟨by linarith, by linarith⟩), hw, sub_self, zero_mul]
    have hc : flatRate (weightTime fun _ => 1) u.1.1.2.2 (u.1.1.1 0) = 0 := by
      rw [flatRate_of_abs_lt _ _ (abs_lt.2 ⟨by linarith, by linarith⟩), hw, sub_self]
    have hsum : ∀ e : Fin (n + 1) → (ℕ → ℝ) × (Fin d → ℝ),
        (∀ i, frameTriple (Function.update u.1.1.1 0 0, u.1.1.2) (e i) i ∈ p.1.1.2 β) →
        ∑ i, frameCoord u i • flatVec (coordInf d) (unitInf d) 0 0 e i =
          (∑ i : Fin n, frameCoord u i.castSucc • e i.castSucc) +
            frameCoord u (Fin.last n) • unitInf d := fun e he => by
      obtain ⟨hj, hl⟩ := coordInf_frames_of_wall p β (by simp) he
      rw [Fin.sum_univ_castSucc, flatVec_zero_last hl]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [flatVec_of_apply_eq_zero (hj _ (Fin.castSucc_lt_last i).ne)]
    constructor
    · rintro ⟨⟨e, he, hz⟩, -⟩
      simp only [pushPt, hφ] at he
      rw [hφ, hc] at hz
      exact ⟨e, he, hz.trans (hsum e he)⟩
    · rintro ⟨e, he, hz⟩
      refine ⟨⟨e, fun i => ?_, ?_⟩, h0⟩
      · simp only [pushPt, hφ]
        exact he i
      · rw [hφ, hc]
        exact hz.trans (hsum e he).symm
  have hT : ∀ e : Fin (n + 1) → (ℕ → ℝ) × (Fin d → ℝ),
      (∀ i, frameTriple (Function.update z.1.1.1 0 0, z.1.1.2) (e i) i ∈ p.1.1.2 β) →
      coordInf d (∑ i : Fin n, frameCoord z i.castSucc • e i.castSucc) = 0 := fun e he => by
    obtain ⟨hj, -⟩ := coordInf_frames_of_wall p β (by simp) he
    simp [map_sum, hj _ (Fin.castSucc_lt_last _).ne]
  have hwt : ∀ e : Fin (n + 1) → (ℕ → ℝ) × (Fin d → ℝ),
      (∑ i : Fin n, frameCoord (wallTriple z) i.castSucc • e i.castSucc) +
          frameCoord (wallTriple z) (Fin.last n) • unitInf d =
        ∑ i : Fin n, frameCoord z i.castSucc • e i.castSucc := fun e => by
    simp [frameCoord_wallTriple, (Fin.castSucc_lt_last _).ne]
  have hkw := key (wallTriple z) (by simp [wallTriple]) (by simp [wallTriple])
  constructor
  · intro hz
    have h0 : 0 ≤ z.1.1.1 0 := hz.2
    obtain ⟨e, he, hv⟩ := (key z h0 hlt).1 hz
    have hv0 : z.1.2.1 0 = frameCoord z (Fin.last n) := by
      have h := congrArg (coordInf d) hv
      rw [map_add, hT e he, map_smul, coordInf_unitInf] at h
      simpa [coordInf] using h
    refine ⟨h0, hv0, hkw.2 ⟨e, by simpa [wallTriple] using he, ?_⟩⟩
    rw [hwt, ← add_left_inj (z.1.2.1 0 • unitInf d), ← vector_eq_wallTriple_add, hv0]
    exact hv
  · rintro ⟨h0, hv0, hw'⟩
    obtain ⟨e, he, hv⟩ := hkw.1 hw'
    refine (key z h0 hlt).2 ⟨e, by simpa [wallTriple] using he, ?_⟩
    rw [vector_eq_wallTriple_add z, hv, hwt, hv0]

/-- **Exact collars are kept all along the flattening.** -/
theorem IsCollared.flattenGraph (p : StableFrBdryTuple n d m k l) (β : Fin m)
    (h : IsCollared p.1.1.1 (p.1.1.2 β)) (w : Fin (l + 1) → ℝ) :
    IsCollared p.1.1.1 (Test.flattenGraph w (p.1.1.2 β)) := by
  obtain ⟨ε, hε, hpos, hcol⟩ := h
  refine ⟨fun q => min (ε q) 1, hε.inf continuousOn_const,
    fun q hq => lt_min (hpos q hq) one_pos, fun z hbox hlt => ?_⟩
  obtain ⟨h01, h11⟩ := weightTime_mem_Icc w z.1.1.2.2.1
  have key : ∀ u : FrGraph n d l, u.1.1.2 = z.1.1.2 → 0 ≤ u.1.1.1 0 →
      u.1.1.1 0 < min (ε z.1.1.2) 1 →
      (u ∈ Test.flattenGraph w (p.1.1.2 β) ↔
        ((pushPt (flatFold (weightTime w)) u.1.1, u.1.2), u.2) ∈ p.1.1.2 β) := by
    intro u hu h0 h1
    obtain ⟨h1e, h11'⟩ := lt_min_iff.1 h1
    have hφ : flatFold (weightTime w) u.1.1.2.2 (u.1.1.1 0) =
        (1 - weightTime w z.1.1.2.2.1) * u.1.1.1 0 := by
      rw [flatFold_of_abs_le _ _ (abs_le.2 ⟨by linarith, by linarith⟩), hu]
    have hc : flatRate (weightTime w) u.1.1.2.2 (u.1.1.1 0) =
        1 - weightTime w z.1.1.2.2.1 := by
      rw [flatRate_of_abs_lt _ _ (abs_lt.2 ⟨by linarith, by linarith⟩), hu]
    have hφ0 : 0 ≤ flatFold (weightTime w) u.1.1.2.2 (u.1.1.1 0) :=
      hφ ▸ mul_nonneg (sub_nonneg.2 h11) h0
    have hφ1 : flatFold (weightTime w) u.1.1.2.2 (u.1.1.1 0) ≤ u.1.1.1 0 :=
      hφ ▸ mul_le_of_le_one_left h0 (by linarith)
    -- the frames over the flattened point are those of a collar
    have hexact : ∀ e : Fin (n + 1) → (ℕ → ℝ) × (Fin d → ℝ),
        (∀ i, frameTriple (pushPt (flatFold (weightTime w)) u.1.1) (e i) i ∈ p.1.1.2 β) →
        ∀ i, flatVec (coordInf d) (unitInf d) (flatRate (weightTime w) u.1.1.2.2 (u.1.1.1 0))
          (flatFold (weightTime w) u.1.1.2.2 (u.1.1.1 0)) e i = e i := by
      intro e he
      have hcol' : ∀ i, coordInf d (e i) = (EuclideanSpace.single i (1 : ℝ)) (Fin.last n) ∧
          wallTriple (frameTriple (pushPt (flatFold (weightTime w)) u.1.1) (e i) i) ∈
            p.1.1.2 β := fun i => by
        have := (hcol (frameTriple (pushPt (flatFold (weightTime w)) u.1.1) (e i) i)
          (show u.1.1.2 ∈ _ from hu ▸ hbox) (by
          show Function.update u.1.1.1 0 _ 0 < ε u.1.1.2
          rw [Function.update_self, hu]
          exact hφ1.trans_lt h1e)).1 (he i)
        exact ⟨this.2.1, this.2.2⟩
      have hj : ∀ j ≠ Fin.last n, coordInf d (e j) = 0 := fun j hj => by
        rw [(hcol' j).1, PiLp.single_apply, if_neg (Ne.symm hj)]
      have hl : e (Fin.last n) = unitInf d := by
        have hm := (hcol' (Fin.last n)).2
        obtain ⟨f, hf, hv⟩ := exists_frames p β hm
        have hzero : (wallTriple (frameTriple (pushPt (flatFold (weightTime w)) u.1.1)
            (e (Fin.last n)) (Fin.last n))).1.2 = 0 := by
          rw [hv]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [frameCoord_wallTriple]
          split_ifs with hi
          · exact zero_smul _ _
          · simp [frameTriple, frameCoord, hi]
        have h := vector_eq_wallTriple_add (frameTriple (n := n)
          (pushPt (flatFold (weightTime w)) u.1.1) (e (Fin.last n)) (Fin.last n))
        rw [hzero, zero_add, show (frameTriple (n := n) (pushPt (flatFold (weightTime w)) u.1.1)
          (e (Fin.last n)) (Fin.last n)).1.2.1 0 = coordInf d (e (Fin.last n)) from rfl,
          (hcol' _).1, PiLp.single_apply, if_pos rfl, one_smul] at h
        exact h
      intro i
      by_cases hi : i = Fin.last n
      · subst hi
        rw [flatVec_exact (coordInf_unitInf d) (by rw [hc]; linarith)
          (abs_le.2 ⟨by linarith, by linarith⟩) hl, hl]
      · exact flatVec_of_apply_eq_zero (hj i hi)
    constructor
    · rintro ⟨⟨e, he, hz⟩, -⟩
      refine (mem_iff_of_frames p β he).2 (hz.trans ?_)
      exact Finset.sum_congr rfl fun i _ => by rw [hexact e he i]; rfl
    · intro hm
      obtain ⟨e, he, hv⟩ := exists_frames p β hm
      refine ⟨⟨e, he, hv.trans ?_⟩, h0⟩
      exact Finset.sum_congr rfl fun i _ => by rw [hexact e he i]; rfl
  have hwall : wallTriple z ∈ Test.flattenGraph w (p.1.1.2 β) ↔ wallTriple z ∈ p.1.1.2 β := by
    have h := key (wallTriple z) rfl (by simp [wallTriple]) (by
      simpa [wallTriple] using lt_min (hpos _ hbox) one_pos)
    rwa [show pushPt (flatFold (weightTime w)) (wallTriple z).1.1 = (wallTriple z).1.1 by
      simp [pushPt, wallTriple, flatFold, flatten_apply_zero]] at h
  have hpush : 0 ≤ z.1.1.1 0 →
      (((pushPt (flatFold (weightTime w)) z.1.1, z.1.2), z.2) ∈ p.1.1.2 β ↔
        z.1.2.1 0 = frameCoord z (Fin.last n) ∧ wallTriple z ∈ p.1.1.2 β) := fun h0 => by
    obtain ⟨h1e, h1'⟩ := lt_min_iff.1 hlt
    have h := hcol ((pushPt (flatFold (weightTime w)) z.1.1, z.1.2), z.2) hbox (by
      show Function.update z.1.1.1 0 _ 0 < ε z.1.1.2
      show Function.update z.1.1.1 0 (flatFold (weightTime w) z.1.1.2.2 (z.1.1.1 0)) 0 < _
      rw [Function.update_self, flatFold_of_abs_le _ _ (abs_le.2 ⟨by linarith, by linarith⟩)]
      exact (mul_le_of_le_one_left h0 (by linarith)).trans_lt h1e)
    refine h.trans ?_
    rw [show wallTriple ((pushPt (flatFold (weightTime w)) z.1.1, z.1.2), z.2) = wallTriple z by
      simp [wallTriple, pushPt, frameCoord]]
    exact and_iff_right (by
      show (0 : ℝ) ≤ Function.update z.1.1.1 0 _ 0
      rw [Function.update_self]
      exact flatFold_nonneg (weightTime_mem_Icc w) _ h0)
  rw [hwall]
  constructor
  · intro hz
    exact ⟨hz.2, (hpush hz.2).1 ((key z rfl hz.2 hlt).1 hz)⟩
  · rintro ⟨h0, h⟩
    exact (key z rfl h0 hlt).2 ((hpush h0).2 h)

end

end CobordismSingularities.Test
