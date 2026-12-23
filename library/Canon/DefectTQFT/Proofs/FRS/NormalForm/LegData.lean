/-
The framings of the legs of boundary fields in coordinates of the plane across the lines.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carry
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LegLaws
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SliceMove
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Leg.LineSide
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Leg.RateInverse

/-!
# The turn of a leg

A leg of a boundary field with a negative germ in a carried settled network has, in the plane
across its line, framings along a smooth direction of the closed half plane on the positive side,
downwards at the boundary and upwards at the end, given by the depth.

## Main results

* `DefectTQFT.FRS.Network.IsSettled.planePart_leg_velocity`: the velocity across the line.
* `DefectTQFT.FRS.Network.IsSettled.exists_legCoords`: the direction.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Manifold
open RibbonGraphB (level)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {N : Network X} {W : X.Bulk → Net.Disc X.carrier} {depth : X.carrier → ℝ}
  {proj : X.carrier → X.carrier}

/-- A leg ends upwards at the coupon of its field. -/
theorem IsBoundaryLeg.framing_one {b : X.Bdry} {r : Fin N.graph.ribbons}
    (hb : N.IsBoundaryLeg b r) : N.framing r 1 = (0, 1) := by
  obtain ⟨c, -, hl⟩ := hb
  have h := N.framing_of_mem_legs (List.mem_of_getElem? hl)
  rwa [show level true = 1 by simp [level]] at h

omit [RightRigidCategory C] in
/-- The vector of the mark at a boundary insertion lies over zero. -/
theorem _root_.DefectTQFT.FRS.Double.mfderiv_incl_vec {m : MarkedPoint C D.surface.surface}
    (h : mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec = 0) :
    (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D.incl m.pt m.vec : EuclideanSpace ℝ (Fin 2) × ℝ) =
      (0, rateAlong (fun y => (D.incl y).2) m.pt m.vec) := by
  have hd := D.contMDiff_incl.mdifferentiableAt (by simp) (x := m.pt)
  have h1 := mfderiv_comp_apply m.pt (g := (Prod.fst : X.carrier × ℝ → X.carrier))
    mdifferentiableAt_fst hd m.vec
  have h2 := mfderiv_comp_apply m.pt (g := (Prod.snd : X.carrier × ℝ → ℝ))
    mdifferentiableAt_snd hd m.vec
  rw [mfderiv_fst] at h1
  rw [mfderiv_snd] at h2
  exact Prod.ext (h1.symm.trans h) h2.symm

namespace IsSettled

variable {b : X.Bdry} {r : Fin N.graph.ribbons}

/-- At the boundary a leg with a negative germ is framed downwards. -/
theorem leg_start (hN : N.IsSettled D depth proj W) (hM : IsCarried D N M)
    (hb : N.IsBoundaryLeg b r)
    (hneg : ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) :
    ∃ β t γ : ℝ, 0 < β ∧ t < 0 ∧
      N.framing r 0 = β • (0, t) + γ • curveVelocity (N.strand r) 0 := by
  obtain ⟨-, e, he, hf, -⟩ := hM
  have hfree : N.graph.IsFree (r, false) := (hN.free r false).2 ⟨rfl, Or.inr ⟨b, hb⟩⟩
  obtain ⟨m, hm, -, -, h0, U, hU, u, -, hcu⟩ := exists_collarEnd (N' := N) (b := (r, false)) he
    hf isClosed_empty (fun z hz _ => hz) (fun r s hs => hN.region.le hs)
    (fun s hs => hN.region.inner r s hs) (notMem_empty _) (hN.region.free_end (r, false) hfree)
  simp only [level, Bool.false_eq_true, if_false] at h0 hU
  obtain ⟨hz, β, γ, hβ, hfr⟩ := hcu 0 ⟨mem_of_mem_nhds hU, le_rfl, zero_le_one⟩
  obtain ⟨m', hm', hpt, -, -, hvec, -, hrate⟩ := D.marks_bdry b
  obtain rfl : m = m' := D.surface.injOn_pt hm hm'
    (D.injective_incl (h0.symm.trans ((hN.leg b r hb).1.trans hpt.symm)))
  refine ⟨β, rateAlong (fun y => (D.incl y).2) m.pt m.vec, γ, hβ, hrate hneg, hfr.trans ?_⟩
  have hmk : halfLineMk (u 0) = halfLineMk 0 := by
    rw [h0, ← he.outEnd] at hz
    exact (congrArg Prod.fst (M.toBordismB.injective_outCollar (he.injective hz))).symm
  rw [pushedVec_eq he, hmk]
  have h : (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun z => e (M.toBordismB.outCollar (halfLineMk 0, z))) m.pt m.vec :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (0, rateAlong (fun y => (D.incl y).2) m.pt m.vec) :=
    (congrArg (fun g => (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g m.pt m.vec :
      EuclideanSpace ℝ (Fin 2) × ℝ)) (funext fun y => he.outEnd y)).trans
        (Double.mfderiv_incl_vec hvec)
  exact congrArg (fun v => β • v + γ • curveVelocity (N.strand r) 0) h

/-- Across the line the velocity of a straight leg has no part. -/
theorem planePart_leg_velocity (hN : N.IsSettled D depth proj W) (hb : N.IsBoundaryLeg b r)
    (hmono : StrictMonoOn (fun s => depth (N.strand r s).1) (Icc 0 1))
    (hline : ∀ s ∈ Icc (0 : ℝ) 1, depth (N.strand r s).1 < 1 ∧
      proj (N.strand r s).1 = X.bdryPt b)
    {c : BoundaryCollar X.carrier} {arc : ℝ → c.base.carrier} {Y : X.carrier → ℝ}
    {C₁ C₀ : EuclideanHalfSpace 1 × c.base.carrier → X.carrier} {ε : ℝ}
    (hL : IsCollarLineChart c depth proj D.height (X.bdryPt b) arc Y C₁ C₀ ε) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    planePart Y (N.strand r s).1 (curveVelocity (N.strand r) s) = 0 := by
  refine Prod.ext ?_ (hN.leg_velocity hb hmono
    (fun t ht => ⟨(hline t ht).1.le, (hline t ht).2⟩) hs).1
  have hY0 : ∀ t ∈ Icc (0 : ℝ) 1, Y (N.strand r t).1 = 0 := fun t ht =>
    hL.coord _ 0 ((hline t ht).2.trans hL.arc_zero.symm)
  show (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y (N.strand r s).1 (curveVelocity (N.strand r) s).1 : ℝ) = 0
  rw [← mfderivWithin_comp_fst (N.strand_contMDiffOn r) hs
      ((hL.coord_smooth hN.isCollar (hline s hs).1 (hline s hs).2).1.mdifferentiableAt (by simp))
      (J := 𝓘(ℝ, ℝ)),
    mfderivWithin_congr (f := fun _ : ℝ => (0 : ℝ)) hY0 (hY0 s hs), mfderivWithin_const]
  rfl

/-- **The direction of the framing of a leg with a negative germ.** -/
theorem exists_legCoords (hN : N.IsSettled D depth proj W) (hM : IsCarried D N M)
    (hb : N.IsBoundaryLeg b r)
    (hneg : ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b))
    (hmono : StrictMonoOn (fun s => depth (N.strand r s).1) (Icc 0 1))
    (hline : ∀ s ∈ Icc (0 : ℝ) 1, depth (N.strand r s).1 < 1 ∧
      proj (N.strand r s).1 = X.bdryPt b)
    {c : BoundaryCollar X.carrier} {arc : ℝ → c.base.carrier} {Y : X.carrier → ℝ}
    {C₁ C₀ : EuclideanHalfSpace 1 × c.base.carrier → X.carrier} {ε : ℝ}
    (hL : IsCollarLineChart c depth proj D.height (X.bdryPt b) arc Y C₁ C₀ ε)
    {σ : ℝ} (hσ : σ * σ = 1)
    (hside : ∀ x, 0 < depth x → depth x < 1 → proj x = X.bdryPt b →
      (∀ v : TangentSpace (𝓡∂ 2) x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth x v = (0 : ℝ) →
          mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y x v = (0 : ℝ) → v = 0) ∧
      ∀ v w : TangentSpace (𝓡∂ 2) x, (0 : ℝ) < mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth x w →
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y x w = (0 : ℝ) → (IsPositivePair X.orientation x v w ↔
          (0 : ℝ) < σ * (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y x v))) :
    ∃ p q : ℝ → ℝ, ContDiffOn ℝ ∞ p (Icc 0 (depth (N.strand r 1).1)) ∧
      ContDiffOn ℝ ∞ q (Icc 0 (depth (N.strand r 1).1)) ∧
      (∀ u ∈ Icc 0 (depth (N.strand r 1).1), 0 ≤ p u) ∧
      (∀ u ∈ Icc 0 (depth (N.strand r 1).1), p u ≠ 0 ∨ q u ≠ 0) ∧
      (p 0 = 0 ∧ q 0 < 0) ∧ 0 < q (depth (N.strand r 1).1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ β > (0 : ℝ), planePart Y (N.strand r s).1 (N.framing r s) =
        β • (σ * p (depth (N.strand r s).1), q (depth (N.strand r s).1)) := by
  obtain ⟨-, e, he, hf, -⟩ := id hM
  have hfit := isFitted_of_agreeOn (N' := N) he hf isClosed_empty ⟨rfl, rfl⟩
    (fun r s hs => hN.region.le hs) (fun r s hs hne => hN.region.lt hs hne)
    (fun b hb => ⟨notMem_empty _, hN.region.free_end b hb⟩) (fun m _ => notMem_empty _)
    fun r s _ h => absurd h (notMem_empty _)
  obtain ⟨ν, hνs, hνc⟩ := hfit.exists_smoothFraming r
  set f := N.strand r with hfdef
  have hfs := N.strand_contMDiffOn r
  obtain ⟨Ω, hΩ, hmem, hYs⟩ := hL.coord_contMDiffOn
  have hfΩ : ∀ s ∈ Icc (0 : ℝ) 1, (f s).1 ∈ Ω := fun s hs => by
    rw [hL.eq_of_proj hN.isCollar (hline s hs).1.le (hline s hs).2]
    exact hmem _ ⟨hN.isCollar.1.nonneg _, (hline s hs).1⟩ 0
  have hvel := fun s hs => hN.leg_velocity hb hmono
    (fun t ht => ⟨(hline t ht).1.le, (hline t ht).2⟩) (s := s) hs
  have hYv : ∀ s ∈ Icc (0 : ℝ) 1, planePart Y (f s).1 (curveVelocity f s) = 0 := fun s hs =>
    hN.planePart_leg_velocity hb hmono hline hL hs
  set P : ℝ → ℝ × ℝ := fun s => planePart Y (f s).1 (ν s) with hPdef
  -- the classes
  have hclass : ∀ s ∈ Icc (0 : ℝ) 1, ∃ β > (0 : ℝ),
      P s = β • planePart Y (f s).1 (N.framing r s) := fun s hs => by
    obtain ⟨β, γ, hβ, hν⟩ := hνc s hs
    refine ⟨β, hβ, ?_⟩
    show planePart Y (f s).1 (ν s) = _
    rw [hν, map_add, map_smul, map_smul, hYv s hs, smul_zero, add_zero]
  have hint : ∀ s ∈ Ioc (0 : ℝ) 1, 0 < depth (f s).1 := fun s hs =>
    (hN.isCollar.1.nonneg _).trans_eq' rfl |>.lt_of_ne' fun h0 => by
      have h1 := (hN.isCollar.1.eq_zero_iff _).1 h0
      rw [← (𝓡∂ 2).compl_interior] at h1
      exact h1 (hN.inside r hb.isPlanar s hs)
  let ℓY : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun s =>
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y (f s).1
  let ℓd : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun s =>
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth (f s).1
  have hpp : ∀ s v, planePart Y (f s).1 v = (ℓY s v.1, v.2) := fun _ _ => rfl
  have hsign : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (P s).1 ∧ ((P s).1 = 0 → (P s).2 ≠ 0) ∧
      (s = 0 → (P s).1 = 0 ∧ (P s).2 < 0) ∧ (s = 1 → 0 < (P s).2) := fun s hs => by
    obtain ⟨β, hβ, hP⟩ := hclass s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · obtain ⟨β', t, γ, hβ', ht, hfr⟩ := hN.leg_start hM hb hneg
      have h0 : P 0 = (0, β * β' * t) := by
        rw [hP, hfr, map_add, map_smul, map_smul, hYv 0 hs, smul_zero, add_zero, hpp]
        simp [mul_assoc]
      rw [h0]
      exact ⟨by simp, fun _ => (mul_neg_of_pos_of_neg (mul_pos hβ hβ') ht).ne,
        fun _ => ⟨rfl, mul_neg_of_pos_of_neg (mul_pos hβ hβ') ht⟩, fun h => absurd h zero_ne_one⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · have h1 : P 1 = (0, β) := by
        rw [hP, hb.framing_one, hpp]
        simp
      rw [h1]
      exact ⟨by simp, fun _ => hβ.ne', fun h => absurd h one_ne_zero, fun _ => hβ⟩
    obtain ⟨hker, hiff⟩ := hside _ (hint s ⟨hs0, hs.2⟩) (hline s hs).1 (hline s hs).2
    have hv := hvel s hs
    have hYv1 : ℓY s (curveVelocity f s).1 = 0 := congrArg Prod.fst (hYv s hs)
    have hdv : 0 < ℓd s (curveVelocity f s).1 := hv.2.2
    refine ⟨?_, fun h0 h2 => ?_, fun h => absurd h hs0.ne', fun h => absurd h hs1.ne⟩
    · rw [hP, hpp]
      rcases (hN.leg b r hb).2 hneg s ⟨hs0, hs1⟩ with h | h
      · rw [h]
        simp
      · have h' : 0 < σ * ℓY s (N.framing r s).1 := (hiff _ _ hv.2.2 hYv1).1 h
        show 0 ≤ σ * (β * ℓY s (N.framing r s).1)
        rw [mul_left_comm]
        exact mul_nonneg hβ.le h'.le
    · rw [hP, hpp] at h0 h2
      have h0' : ℓY s (N.framing r s).1 = 0 := (mul_eq_zero.1 h0).resolve_left hβ.ne'
      have h2' : (N.framing r s).2 = 0 := (mul_eq_zero.1 h2).resolve_left hβ.ne'
      set l := ℓd s (N.framing r s).1 / ℓd s (curveVelocity f s).1
      set n : EuclideanSpace ℝ (Fin 2) := (N.framing r s).1 - l • (curveVelocity f s).1 with hn
      have h1 : ℓd s n = 0 := by
        rw [hn, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hdv.ne', sub_self]
      have h1' : ℓY s n = 0 := by
        rw [hn, map_sub, map_smul, h0', hYv1, smul_zero, sub_zero]
      have hz : (N.framing r s).1 - l • (curveVelocity f s).1 = 0 := hker n h1 h1'
      refine one_ne_zero (α := ℝ)
        ((LinearIndependent.pair_iff.1 (N.framing_independent r s hs) (-l) 1 ?_).2)
      refine Prod.ext ?_ ?_
      · show -l • (curveVelocity f s).1 + (1 : ℝ) • (N.framing r s).1 = 0
        rw [one_smul, neg_smul, neg_add_eq_sub]
        exact hz
      · show -l • (curveVelocity f s).2 + (1 : ℝ) • (N.framing r s).2 = 0
        rw [hv.1, h2', smul_zero, smul_zero, add_zero]
  -- smoothness
  have hPs : ContDiffOn ℝ ∞ P (Icc 0 1) := by
    have h := (contMDiff_equivTangentBundleProd (I := 𝓡∂ 2) (M := X.carrier) (I' := 𝓘(ℝ, ℝ))
      (M' := ℝ) (n := ∞)).comp_contMDiffOn hνs
    have h1 := (hYs.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hΩ.uniqueMDiffOn).comp
      (contMDiff_fst.comp_contMDiffOn h) fun s hs => hfΩ s hs
    have h1' : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
        (fun s => (⟨Y (f s).1, (P s).1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (Icc 0 1) :=
      h1.congr fun s hs => Bundle.TotalSpace.ext rfl (heq_of_eq
        (DFunLike.congr_fun (mfderivWithin_of_isOpen hΩ (hfΩ s hs)).symm (ν s).1))
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
        (fun s => (⟨(f s).2, (ν s).2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (Icc 0 1) :=
      contMDiff_snd.comp_contMDiffOn h
    exact contMDiffOn_iff_contDiffOn.1
      (contMDiffOn_prod_module_iff _ |>.2
        ⟨(Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.1 h1').2,
          (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.1 h2).2⟩)
  -- by the depth
  set g := fun s => depth (f s).1
  have hg : ContDiffOn ℝ ∞ g (Icc 0 1) := contMDiffOn_iff_contDiffOn.1
    (hN.isCollar.1.contMDiff.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn hfs))
  have hgd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < derivWithin g (Icc 0 1) s := fun s hs => by
    refine (hvel s hs).2.2.trans_eq ?_
    rw [← mfderivWithin_comp_fst hfs hs (hN.isCollar.1.contMDiff.mdifferentiableAt (by simp))
      (J := 𝓘(ℝ, ℝ)), mfderivWithin_eq_fderivWithin]
    rfl
  have hg0 : g 0 = 0 := by
    show depth (N.strand r 0).1 = 0
    rw [(hN.leg b r hb).1]
    exact (hN.isCollar.1.eq_zero_iff _).2 (X.bdryPt_boundary b)
  obtain ⟨ψ, hψ, hψl, hψm⟩ := exists_rateInverse hg hgd
  rw [hg0] at hψ hψm
  have hcomp := hPs.comp hψ hψm
  have hψ0 : ψ 0 = 0 := by
    have h := hψl 0 ⟨le_rfl, zero_le_one⟩
    rwa [hg0] at h
  have hψ1 : ψ (g 1) = 1 := hψl 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨fun u => σ * (P (ψ u)).1, fun u => (P (ψ u)).2, contDiffOn_const.mul hcomp.fst,
    hcomp.snd, fun u hu => (hsign _ (hψm u hu)).1, fun u hu => ?_, ?_, ?_, fun s hs => ?_⟩
  · refine (em ((P (ψ u)).1 = 0)).symm.imp (fun h => mul_ne_zero ?_ h) (hsign _ (hψm u hu)).2.1
    exact fun h => by simp [h] at hσ
  · obtain ⟨h1, h2⟩ := (hsign 0 ⟨le_rfl, zero_le_one⟩).2.2.1 rfl
    simp only [hψ0, h1, mul_zero]
    exact ⟨trivial, h2⟩
  · show 0 < (P (ψ (g 1))).2
    rw [hψ1]
    exact (hsign 1 ⟨zero_le_one, le_rfl⟩).2.2.2 rfl
  · obtain ⟨β, hβ, hP⟩ := hclass s hs
    refine ⟨β⁻¹, inv_pos.2 hβ, ?_⟩
    show _ = β⁻¹ • (σ * (σ * (P (ψ (g s))).1), (P (ψ (g s))).2)
    rw [hψl s hs, ← mul_assoc, hσ, one_mul, Prod.mk.eta, hP, inv_smul_smul₀ hβ.ne']

end IsSettled

end DefectTQFT.FRS.Network

end
