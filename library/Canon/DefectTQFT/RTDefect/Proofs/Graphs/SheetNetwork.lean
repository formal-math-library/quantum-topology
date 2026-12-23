/-
Networks of the prescription on sheets without bulk insertions.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Adapted
import Canon.DefectTQFT.Proofs.FRS.Filling.Existence
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SliceMove
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.NearlyFRS

/-!
# Networks on sheets without bulk insertions

On a sheet without bulk insertion whose boundary insertions are positive a network of the
prescription lies in the slice and is framed vertically, so it follows the prescription nearly;
for a network which does so the double enters only through its interior, and it is fitted to
every connecting manifold whose collar is a push along whose lines the ribbons leave their
insertions.

## Main results

* `FieldTheoryResults.RTDefect.isFRS_of_isEmpty_bulk`, `FieldTheoryResults.RTDefect.strandFigure_eq_of_double`:
  independence of the double.
* `FieldTheoryResults.RTDefect.isNearlyFRS_of_isFRS`: prescribed networks are nearly prescribed.
* `FieldTheoryResults.RTDefect.isFitted_of_push`: fitting.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Manifold DefectTQFT.FRS
open RibbonGraphB (level)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} [IsEmpty X.Bulk]
  {D : Double X} {N : Network X}

/-- Without bulk insertions the prescription does not depend on the double. -/
theorem isFRS_of_isEmpty_bulk (hN : N.IsFRS D) (D' : Double X) : N.IsFRS D' := by
  obtain ⟨hA, ⟨h1, h2, h3, Φ, O, hd, -⟩, hC⟩ := hN
  exact ⟨hA, ⟨h1, h2, h3, Φ, O, hd, fun p => isEmptyElim p⟩, hC⟩

/-- Without bulk insertions the ribbons lie in the slice. -/
theorem strand_snd_eq_zero (hN : N.IsFRS D) (r : Fin N.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (N.strand r s).2 = 0 :=
  (hN.2.1.1 r fun p => isEmptyElim p).1 s hs

omit [IsEmpty X.Bulk] in
/-- In the slice the figure does not depend on the double. -/
theorem strandFigure_eq_of_double (hN : IsNearlyFRS N) (D D' : Double X) :
    N.strandFigure D.height = N.strandFigure D'.height := by
  have hiff : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ((N.strand r s).2 ^ 2 < D.height (N.strand r s).1 ↔
      (N.strand r s).2 ^ 2 < D'.height (N.strand r s).1) := fun r s hs => by
    have hpos : ∀ (E : Double X) x, 0 < E.height x ↔ x ∉ (𝓡∂ 2).boundary X.carrier := fun E x => by
      rw [← E.isBoundaryDefining.eq_zero_iff, (E.isBoundaryDefining.nonneg x).lt_iff_ne, ne_comm]
    rw [hN.slice r s hs, zero_pow two_ne_zero, hpos, hpos]
  refine Set.ext fun z => exists_congr fun r => exists_congr fun s => ?_
  exact and_congr_right fun hs => and_congr_left fun _ => hiff r s hs

/-- With positive boundary insertions every framing is vertical. -/
theorem framing_eq_vertical (hN : N.IsFRS D)
    (hpos : ∀ b, IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b))
    (r : Fin N.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : N.framing r s = (0, 1) := by
  have hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, N.framing r t = (0, 1) :=
    hN.2.1.2.1 r (fun p => isEmptyElim p) fun b _ => hpos b
  have hleg : ∀ e, ¬ N.graph.IsFree (r, e) → N.framing r (level e) = (0, 1) := fun e he => by
    obtain ⟨c, top, hm⟩ : ∃ c top, (r, e) ∈ N.graph.legs c top := by
      by_contra hno
      exact he ⟨N.annular_eq r, fun c top hm => hno ⟨c, top, hm⟩⟩
    exact N.framing_of_mem_legs hm
  rcases hs.1.eq_or_lt with h0 | h0
  · subst h0
    by_cases hf : N.graph.IsFree (r, false)
    · refine Prod.ext (N.framing_fst_zero
        (eventually_nhdsWithin_of_forall fun t ht => by rw [hIoo t ht])) ?_
      have : (𝓝[Ioo 0 1] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
      exact tendsto_nhds_unique (((N.continuousOn_framing_snd r) 0 hs).mono_left
          (nhdsWithin_mono _ Ioo_subset_Icc_self))
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht =>
          (congrArg Prod.snd (hIoo t ht)).symm))
    · exact hleg false hf
  rcases hs.2.eq_or_lt with h1 | h1
  · subst h1
    exact hleg true fun hf => Bool.noConfusion ((hN.1.2.2.2.2.2 r true).1 hf).1
  exact hIoo s ⟨h0, h1⟩

/-- A network of the prescription follows it nearly. -/
theorem isNearlyFRS_of_isFRS (hN : N.IsFRS D)
    (hpos : ∀ b, IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) :
    IsNearlyFRS N := by
  obtain ⟨hA, hB, d, π, hcol, hsh, hfaces⟩ := id hN
  exact ⟨fun c => Or.inl (hA.1 c), hA.2.2.2.1, fun c i r h => Or.inl (hA.2.2.2.2.1 c i r h),
    fun r e => (hA.2.2.2.2.2 r e).trans (and_congr_right fun _ =>
      ⟨fun h => h.resolve_left fun ⟨p, _⟩ => isEmptyElim p, Or.inr⟩),
    fun r s hs => (hB.1 r fun p => isEmptyElim p).1 s hs,
    fun r s hs => (hB.1 r fun p => isEmptyElim p).2 s hs,
    fun r s hs => framing_eq_vertical hN hpos r hs,
    fun b r h => (hB.2.2.1 b r h).1,
    d, π, hcol, hsh, hfaces, fun c hc => absurd (hA.1 c) (not_hasShape_of_isPendingCoupon hc)⟩

omit [IsEmpty X.Bulk] in
/-- A network which follows the prescription nearly lies in the region of every double, inside it
off its free ends. -/
theorem IsNearlyFRS.mem_region (hN : IsNearlyFRS N) (D : Double X) (r : Fin N.graph.ribbons)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (N.strand r s).2 ^ 2 ≤ D.height (N.strand r s).1 ∧
      ((∀ b, N.graph.IsFree (r, b) → s ≠ level b) →
        (N.strand r s).2 ^ 2 < D.height (N.strand r s).1) := by
  rw [hN.slice r s hs, zero_pow two_ne_zero]
  refine ⟨D.isBoundaryDefining.nonneg _, fun hne => ?_⟩
  have hint : (N.strand r s).1 ∈ (𝓡∂ 2).interior X.carrier := by
    rcases hs.1.eq_or_lt with rfl | h
    · obtain ⟨c, q, hq, he⟩ := N.exists_plaque_eq_of_not_isFree (b := (r, false))
        fun hf => hne false hf rfl
      rw [show N.strand r 0 = N.strand r (level false) from rfl, he]
      exact N.plaque_interior c q hq
    · exact hN.inside r s ⟨h, hs.2⟩
  exact (D.isBoundaryDefining.nonneg _).lt_of_ne fun h0 =>
    disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hint
      ((D.isBoundaryDefining.eq_zero_iff _).1 h0.symm)

/-- **Fitting.**  A network whose ribbons leave their insertions along the lines of a push is
fitted to a connecting manifold whose collar follows the push. -/
theorem isFitted_of_push {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {e : W.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold W e) (hN : IsNearlyFRS N)
    (hpos : ∀ b, IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b))
    {Ψ : EuclideanHalfSpace 1 × X.carrier → X.carrier}
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : δ ≤ 1 / 2)
    (hform : ∀ σ ∈ Icc 0 δ, ∀ y, e (W.outCollar (halfLineMk σ, y)) =
      (Ψ (halfLineMk (ρ * σ), (D.incl y).1), (1 - σ) * (D.incl y).2))
    (hline : ∀ b r, N.IsBoundaryLeg b r → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), ∃ u ∈ Icc 0 (ρ * δ),
      N.strand r s = (Ψ (halfLineMk u, X.bdryPt b), 0)) :
    IsFitted D W e N := by
  have hshape : ∀ {c b}, N.kind c = .boundaryField b → N.HasShape c := fun {c b} hc =>
    (hN.shape c).resolve_right fun h => by simpa [hc] using h.1
  refine ⟨fun r => exists_smoothFraming_of_local fun s _ =>
    HasSmoothFramingAt.of_vertical univ_mem fun t ht => hN.vertical r t ht.2,
    fun r s hs => (hN.mem_region D r hs).1, fun r s hs => (hN.mem_region D r hs).2,
    fun b hb => ?_, fun m hm => ?_⟩
  · obtain ⟨r, a⟩ := b
    obtain ⟨rfl, i, hi⟩ := (hN.free r a).1 hb
    obtain ⟨m, hm, hpt, hmp, hcol, hvec, hrate, -⟩ := D.marks_bdry i
    have hstart : N.strand r 0 = D.incl m.pt := (hN.leg_start i r hi).trans hpt.symm
    refine ⟨m, hm, ?_, hmp.trans (by simp [RibbonGraphB.upward, N.dir_eq]), hstart, ?_⟩
    · obtain ⟨c₀, hc₀, hl⟩ := hi
      have h := N.bottom_getElem? (hshape hc₀) hl
      rw [hc₀] at h
      rw [hcol]
      simpa [CouponKind.bottom] using h
    filter_upwards [hline i r hi, self_mem_nhdsWithin] with s ⟨u, hu, hstr⟩ hs
    set σ : ℝ := u / ρ
    have hσ : σ ∈ Icc 0 δ := ⟨div_nonneg hu.1 hρ.le, (div_le_iff₀' hρ).2 hu.2⟩
    have hρσ : ρ * σ = u := mul_div_cancel₀ _ hρ.ne'
    have hpush : pushedVec W e m σ =
        (0, (1 - σ) * rateAlong (fun z => (D.incl z).2) m.pt m.vec) := by
      rw [pushedVec_of_push he hΨ (Eventually.of_forall fun y => hform σ hσ y)]
      refine Prod.ext ?_ rfl
      have hx : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt :=
        (contMDiff_fst.comp D.contMDiff_incl).mdifferentiableAt (by simp)
      have hs' : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (fun x => Ψ (halfLineMk (ρ * σ), x))
          (D.incl m.pt).1 :=
        (hΨ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
      let L := mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => Ψ (halfLineMk (ρ * σ), x)) (D.incl m.pt).1
      exact ((congrArg (fun T => T m.vec) (mfderiv_comp m.pt hs' hx)).trans
        ((congrArg L hvec).trans (map_zero L)))
    have hpos' : 0 < (1 - σ) * rateAlong (fun z => (D.incl z).2) m.pt m.vec :=
      mul_pos (by linarith [hσ.2]) (hrate (hpos i))
    refine ⟨σ, ((1 - σ) * rateAlong (fun z => (D.incl z).2) m.pt m.vec)⁻¹, 0, inv_pos.2 hpos',
      ?_, ?_⟩
    · rw [hform σ hσ, hρσ, hpt, mul_zero]
      exact hstr
    · rw [hpush, hN.vertical r s hs, zero_smul, add_zero]
      exact Prod.ext (smul_zero _).symm (inv_mul_cancel₀ hpos'.ne').symm
  · obtain ⟨p, -⟩ | ⟨i, hi⟩ := D.marks_over m hm
    · exact isEmptyElim p
    obtain ⟨c₀, hc₀, -⟩ := hN.field i
    obtain ⟨r, hr⟩ := N.exists_bottom (hshape hc₀) (i := 1)
      (by rw [hc₀]; simp [CouponKind.bottom])
    have hi' : N.IsBoundaryLeg i r := ⟨c₀, hc₀, hr⟩
    refine ⟨(r, false), (hN.free r false).2 ⟨rfl, i, hi'⟩,
      (hN.leg_start i r hi').trans (Prod.ext hi ?_)⟩
    have hsq : (D.incl m.pt).2 ^ 2 = 0 := (D.incl_level m.pt).trans
      ((D.isBoundaryDefining.eq_zero_iff _).2 (hi ▸ X.bdryPt_boundary i))
    exact ((pow_eq_zero_iff two_ne_zero).1 hsq).symm

end FieldTheoryResults.RTDefect

end
