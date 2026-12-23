/-
The Thom spaces of a Madsen–Tillmann spectrum as one-point compactifications.
-/
import Canon.CobordismProgram.MadsenTillmann
import Canon.Lemmas.CobordismProgram.Theta.InfiniteGrassmannian
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The spaces of a Madsen–Tillmann spectrum as one-point compactifications

The `n`-th space of `CobordismProgram.madsenTillmann θ` is a disc bundle with its sphere bundle
collapsed.  Over a compact base, as for the universal structure and for orientations, it is the
one-point compactification of the total space of the complement bundle.

## Main results

* `Checks.ThomCompactification.continuous_extend`: an open embedding into a Hausdorff space
  collapses that space onto the one-point compactification.
* `Checks.ThomCompactification.exists_homeomorph_onePoint`: the comparison of the two Thom spaces.
* `Checks.ThomCompactification.isCompact_stage_id`: it applies to the universal structure.
-/

noncomputable section

namespace Checks.ThomCompactification

open CobordismProgram CobordismProgram.MadsenTillmann OpenPartialHomeomorph Set Topology

/-- The inverse of an open embedding into a Hausdorff space, extended by the point at infinity, is
continuous. -/
theorem continuous_extend {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] [T2Space Y]
    {j : E → Y} (hj : IsOpenEmbedding j) :
    Continuous (Function.extend j ((↑) : E → OnePoint E) fun _ => OnePoint.infty) := by
  refine continuous_def.2 fun U hU => ?_
  have hy (y : Y) (h : ¬ ∃ q, j q = y) :
      Function.extend j ((↑) : E → OnePoint E) (fun _ => OnePoint.infty) y = OnePoint.infty :=
    Function.extend_apply' _ _ _ h
  by_cases h : OnePoint.infty ∈ U
  · convert (((OnePoint.isOpen_iff_of_mem h).1 hU).2.image hj.continuous).isClosed.isOpen_compl
      using 1
    ext y
    by_cases h' : ∃ q, j q = y
    · obtain ⟨q, rfl⟩ := h'
      simp [hj.injective.extend_apply, hj.injective.eq_iff]
    · simpa [hy y h', h] using fun q _ e => h' ⟨q, e⟩
  · convert hj.isOpenMap _ (hU.preimage OnePoint.continuous_coe) using 1
    ext y
    by_cases h' : ∃ q, j q = y
    · obtain ⟨q, rfl⟩ := h'
      simp [hj.injective.extend_apply, hj.injective.eq_iff]
    · simpa [hy y h', h] using fun q _ e => h' ⟨q, e⟩

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (n : ℕ)

/-- The total space of the complement bundle over the part of `X` of the planes of `ℝ^n`: the pairs
of a point and a vector of `ℝ^n` that is orthogonal to its plane. -/
abbrev Complement : Type :=
  {p : X × EuclideanSpace ℝ (Fin n) // p.1 ∈ stage θ n ∧ ∀ w ∈ (θ p.1).1, ∑ i, p.2 i * w i = 0}

/-- A vector is orthogonal to a plane when it is orthogonal to the columns of the projection. -/
theorem orthogonal_iff (W : TopCat.infiniteGrassmannian d) (v : EuclideanSpace ℝ (Fin n)) :
    (∀ w ∈ W.1, ∑ i, v i * w i = 0) ↔ ∀ m, ∑ i, v i * Theta.projColumn W m i = 0 := by
  refine ⟨fun h m => h _ (Theta.projColumn_spec W m).1, fun h w hw => ?_⟩
  rw [← Theta.span_projColumn W] at hw
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨m, rfl⟩ := hw; exact h m
  | zero => simp
  | add w w' _ _ h h' => simp [mul_add, Finset.sum_add_distrib, h, h']
  | smul r w _ h => simp [mul_left_comm _ r, ← Finset.mul_sum, h]

/-- Over a compact part of `X` the disc bundle is compact. -/
theorem compactSpace_disc (h : IsCompact (stage θ n)) : CompactSpace (Disc θ n) := by
  have hc : IsClosed {p : X × EuclideanSpace ℝ (Fin n) |
      ∀ w ∈ (θ p.1).1, ∑ i, p.2 i * w i = 0} := by
    simp only [orthogonal_iff, ofPred_forall]
    refine isClosed_iInter fun m => isClosed_eq (continuous_finsetSum _ fun i _ => ?_)
      continuous_const
    exact ((PiLp.continuous_apply 2 _ i).comp continuous_snd).mul
      ((Theta.continuous_projColumn m i).comp (θ.continuous.comp continuous_fst))
  refine (isCompact_iff_compactSpace (s := {p : X × EuclideanSpace ℝ (Fin n) | p.1 ∈ stage θ n ∧
    (∀ w ∈ (θ p.1).1, ∑ i, p.2 i * w i = 0) ∧ ‖p.2‖ ≤ 1})).1 ?_
  convert (h.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).inter_right hc using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_closedBall_zero_iff]
  tauto

/-- A vector as a vector of length less than one in the same direction. -/
def shrink (q : Complement θ n) : Disc θ n :=
  ⟨(q.1.1, univUnitBall q.1.2), q.2.1, fun w hw => by
    simp [univUnitBall_apply, mul_assoc, ← Finset.mul_sum, q.2.2 w hw],
    (mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ q.1.2))).le⟩

/-- The shrunk vectors are those of length less than one. -/
theorem range_shrink : range (shrink θ n) = {p | ‖p.1.2‖ < 1} := by
  ext p
  refine ⟨?_, fun hp => ?_⟩
  · rintro ⟨q, rfl⟩
    exact mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ q.1.2))
  · refine ⟨⟨(p.1.1, univUnitBall.symm p.1.2), p.2.1, fun w hw => ?_⟩, Subtype.ext (Prod.ext rfl
      (univUnitBall.right_inv (mem_ball_zero_iff.2 hp)))⟩
    simp [univUnitBall_symm_apply, mul_assoc, ← Finset.mul_sum, p.2.2.1 w hw]

/-- Shrinking is an open embedding, onto the vectors of length less than one. -/
theorem isOpenEmbedding_shrink : IsOpenEmbedding (shrink θ n) := by
  have hΦ : IsOpenEmbedding (Prod.map id univUnitBall :
      X × EuclideanSpace ℝ (Fin n) → X × EuclideanSpace ℝ (Fin n)) :=
    IsOpenEmbedding.id.prodMap (univUnitBall.isOpenEmbedding rfl)
  refine ⟨.of_comp (Continuous.subtype_mk (hΦ.continuous.comp continuous_subtype_val) _)
    continuous_subtype_val (hΦ.isEmbedding.comp .subtypeVal), ?_⟩
  convert isOpen_lt (f := fun p : Disc θ n => ‖p.1.2‖) (g := fun _ => 1)
    (continuous_snd.comp continuous_subtype_val).norm continuous_const using 1
  exact range_shrink θ n

/-- **The Thom space is the one-point compactification.** Over a compact part of a Hausdorff space
`X` the `n`-th space of the Madsen–Tillmann spectrum is the one-point compactification of the
complement bundle, the base point being the point at infinity. -/
theorem exists_homeomorph_onePoint [T2Space X] (h : IsCompact (stage θ n)) :
    ∃ e : (madsenTillmann θ).space n ≃ₜ OnePoint (Complement θ n),
      e ((madsenTillmann θ).base n) = OnePoint.infty ∧
        ∀ q : Complement θ n, e (ThomSpace.mk θ (shrink θ n q)) = q := by
  have : T2Space (Disc θ n) := inferInstanceAs (T2Space {p : X × EuclideanSpace ℝ (Fin n) // _})
  have := compactSpace_disc θ n h
  have hj := isOpenEmbedding_shrink θ n
  have : CompactSpace ((madsenTillmann θ).space n) := Quot.compactSpace
  have : LocallyCompactSpace (Complement θ n) := hj.locallyCompactSpace
  have hc (p : Disc θ n) (hp : ‖p.1.2‖ = 1) : Function.extend (shrink θ n)
      ((↑) : _ → OnePoint (Complement θ n)) (fun _ => OnePoint.infty) p = OnePoint.infty :=
    Function.extend_apply' _ _ _ fun h => by
      have := (range_shrink θ n).subset h
      exact absurd hp this.ne
  have hq (q : Complement θ n) : Function.extend (shrink θ n)
      ((↑) : _ → OnePoint (Complement θ n)) (fun _ => OnePoint.infty) (shrink θ n q) = q :=
    hj.injective.extend_apply ..
  let f : ThomSpace θ n → OnePoint (Complement θ n) :=
    Quot.lift (Sum.elim (Function.extend (shrink θ n) (↑) fun _ => OnePoint.infty)
      fun _ => OnePoint.infty) (by rintro _ _ ⟨p, rfl, rfl, hp⟩; exact hc p hp)
  have hf : Continuous f := continuous_quot_lift _ ((continuous_extend hj).sumElim continuous_const)
  let e : ThomSpace θ n ≃ OnePoint (Complement θ n) :=
    { toFun := f
      invFun z := z.elim (ThomSpace.base θ n) fun q => ThomSpace.mk θ (shrink θ n q)
      left_inv := by
        rintro ⟨p | u⟩
        · obtain hp | hp := p.2.2.2.lt_or_eq
          · obtain ⟨q, rfl⟩ := (range_shrink θ n).superset hp
            exact congrArg (OnePoint.elim · _ _) (hq q)
          · exact (congrArg (OnePoint.elim · _ _) (hc p hp)).trans (ThomSpace.mk_eq_base θ hp).symm
        · rfl
      right_inv := by
        rintro (_ | q)
        · rfl
        · exact hq q }
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hf, rfl, hq⟩

/-- The planes of `ℝ^n` form a compact part of the infinite Grassmannian, so the theorem applies to
the spectrum `MTO(d)` of the structure without data. -/
theorem isCompact_stage_id :
    IsCompact (stage (ContinuousMap.id (TopCat.infiniteGrassmannian d)) n) := by
  have hS : IsCompact {v : Fin d → EuclideanSpace ℝ (Fin n) | Orthonormal ℝ v} := by
    refine (isCompact_univ_pi fun _ => isCompact_closedBall 0 1).of_isClosed_subset ?_
      fun v (hv : Orthonormal ℝ v) i _ => mem_closedBall_zero_iff.2 (hv.1 i).le
    simp only [orthonormal_iff_ite, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop)
      continuous_const
  have : CompactSpace {v : Fin d → EuclideanSpace ℝ (Fin n) // Orthonormal ℝ v} :=
    isCompact_iff_compactSpace.1 hS
  convert isCompact_range (Theta.continuous_plane (d := d) n) using 1
  ext W
  constructor
  · intro (hW : W.1 ≤ LinearMap.range (TopCat.finiteCoordinates n))
    have hV := Submodule.map_comap_eq_self hW
    set V := W.1.comap (TopCat.finiteCoordinates n)
    have hd : Module.finrank ℝ V = d := by
      rw [← Theta.finrank_eq W, ← hV]
      exact (Submodule.equivMapOfInjective _ (TopCat.finiteCoordinates_injective n) V).finrank_eq
    let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hd)
    refine ⟨⟨fun i => b i, b.orthonormal.comp_linearIsometry V.subtypeₗᵢ⟩, Subtype.ext ?_⟩
    change Submodule.span ℝ (range (TopCat.finiteCoordinates n ∘ V.subtype ∘ b)) = W.1
    rw [range_comp, range_comp, ← Submodule.map_span, ← Submodule.map_span, ← b.coe_toBasis,
      b.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype, hV]
  · rintro ⟨v, rfl⟩
    exact Submodule.span_le.2 (range_subset_iff.2 fun i => LinearMap.mem_range_self _ _)

end Checks.ThomCompactification
