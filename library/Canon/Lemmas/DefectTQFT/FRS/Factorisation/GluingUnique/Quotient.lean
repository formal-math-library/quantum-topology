/-
The homeomorphism between two gluing cobordisms of the same caps.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Extended
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingParametrisation
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Two parametrisations of gluing cobordisms

Two parametrised gluing cobordisms of the same caps are homeomorphic by a map that carries one
parametrisation to the other; it respects the ends and is a local diffeomorphism at the points of
the heights strictly between the ends.

## Main results

* `DefectTQFT.FRS.IsGluingParam.exists_homeomorph`: the homeomorphism.
* `DefectTQFT.FRS.IsGluingParam.isLocalDiffeomorphAt_homeomorph`: its regularity inside.
-/

open CategoryTheory DGGPR RibbonGraphB Set Topology Function
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

theorem pole_mem (b : Bool) : pole b ∈ hemisphere b := by
  cases b <;> simp [pole, hemisphere, roundSphere]

theorem flipZ_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ hemisphere true) : flipZ p ∈ hemisphere false := by
  obtain ⟨h1, h2⟩ := hp
  simp only [hemisphere, roundSphere, flipZ, mem_ofPred_eq, if_true, one_mul] at h1 h2 ⊢
  exact ⟨by rwa [neg_sq], by simpa using h2⟩

/-- The point of a meridian at the coordinate `x` lies in its hemisphere. -/
theorem meridian_mem {x : ℝ} (hx : x ^ 2 ≤ 1) (b : Bool) :
    ((x, 0, (if b then 1 else -1) * Real.sqrt (1 - x ^ 2)) : ℝ × ℝ × ℝ) ∈ hemisphere b := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - x ^ 2 by linarith)
  refine ⟨?_, ?_⟩ <;> cases b <;>
    simp only [roundSphere, mem_ofPred_eq, Bool.false_eq_true, if_true, if_false] <;>
    nlinarith [Real.sqrt_nonneg (1 - x ^ 2)]

/-- The coordinates along a meridian of a coupon stay in the unit interval. -/
theorem sq_width_mul_le {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (a : unitSquare) :
    (δ * ((a : ℝ × ℝ).1 - 1 / 2)) ^ 2 ≤ 1 := by
  have h := a.2.1
  rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_pos hδ.1]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hδ.2.le) (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [h.1, h.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C}

namespace ArcPairs

variable (P : ArcPairs S)

/-- The seam of the top is closed. -/
theorem isClosed_seam : IsClosed P.seam := by
  have hr : IsCompact P.rims := by
    refine isCompact_iUnion fun i => isCompact_iUnion fun b => ?_
    obtain ⟨O, -, hO, hs⟩ := P.contMDiffOn_cap i b
    have hh : {p ∈ hemisphere b | p.2.2 = 0} = spacePoint '' {x : S2 | (spacePoint x).2.2 = 0} := by
      ext p
      exact ⟨fun h => ⟨ofSpace p, by simpa [spacePoint_ofSpace h.1.1] using h.2,
        spacePoint_ofSpace h.1.1⟩, by
          rintro ⟨x, hx, rfl⟩
          exact ⟨⟨spacePoint_mem_roundSphere x, by simp [show (spacePoint x).2.2 = 0 from hx]⟩, hx⟩⟩
    have hc := contMDiff_spacePoint.continuous
    refine IsCompact.image_of_continuousOn ?_ (hs.continuousOn.mono ((sep_subset _ _).trans hO))
    exact hh ▸ (isClosed_eq hc.snd.snd continuous_const).isCompact.image hc
  exact (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const).inter
    (hr.isClosed.preimage continuous_snd)

end ArcPairs

namespace IsGluingParam

variable {P : ArcPairs S} {glue glue' : S.surface.carrier → T.surface.carrier}
  {N N' : DecoratedCobordism S T} {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier}
  {q' : Icc (0 : ℝ) 1 × S.surface.carrier → N'.toBordismB.carrier} {δ δ' : ℝ}

/-- **Two gluing cobordisms of the same caps are homeomorphic, respecting the
parametrisations.** -/
theorem exists_homeomorph (h : IsGluingParam P glue N q δ) (h' : IsGluingParam P glue N' q' δ') :
    ∃ e : N.toBordismB.carrier ≃ₜ N'.toBordismB.carrier, (∀ a, e (q a) = q' a) ∧
      (∀ y, e (N.toBordismB.inEnd y) = N'.toBordismB.inEnd y) ∧
      ∀ y, e (N.toBordismB.outEnd y) = N'.toBordismB.outEnd y := by
  let Q : C(Icc (0 : ℝ) 1 × S.surface.carrier, N.toBordismB.carrier) := ⟨q, h.continuous⟩
  let Q' : C(Icc (0 : ℝ) 1 × S.surface.carrier, N'.toBordismB.carrier) := ⟨q', h'.continuous⟩
  have hq : IsQuotientMap Q := IsQuotientMap.of_surjective_continuous h.surjective h.continuous
  have hq' : IsQuotientMap Q' := IsQuotientMap.of_surjective_continuous h'.surjective h'.continuous
  have hf : FactorsThrough Q' Q := fun a b e => (h'.eq_iff a b).2 ((h.eq_iff a b).1 e)
  have hf' : FactorsThrough Q Q' := fun a b e => (h.eq_iff a b).2 ((h'.eq_iff a b).1 e)
  have e1 : ∀ a, hq.lift Q' hf (q a) = q' a := fun a =>
    DFunLike.congr_fun (hq.lift_comp Q' hf) a
  have e2 : ∀ a, hq'.lift Q hf' (q' a) = q a := fun a =>
    DFunLike.congr_fun (hq'.lift_comp Q hf') a
  let e : N.toBordismB.carrier ≃ₜ N'.toBordismB.carrier :=
    { toFun := hq.lift Q' hf
      invFun := hq'.lift Q hf'
      left_inv := fun x => by obtain ⟨a, rfl⟩ := h.surjective x; rw [e1, e2]
      right_inv := fun x => by obtain ⟨a, rfl⟩ := h'.surjective x; rw [e2, e1]
      continuous_toFun := (hq.lift Q' hf).continuous
      continuous_invFun := (hq'.lift Q hf').continuous }
  refine ⟨e, e1, fun y => ?_, fun y => ?_⟩
  · rw [← h.inEnd, ← h'.inEnd]
    exact e1 _
  · obtain ⟨s, hs, rfl⟩ := h.surj_glue y
    rw [← h.outEnd s hs, ← h'.outEnd s hs]
    exact e1 _

/-- At the heights between the ends a parametrisation is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt (h : IsGluingParam P glue N q δ)
    {a : Icc (0 : ℝ) 1 × S.surface.carrier} (ha : (a.1 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ q a := by
  have hs : a ∉ P.seam := fun hs => ha.2.ne hs.1
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
    ((P.isClosed_seam.isOpen_compl.eventually_mem hs).mono fun y hy => (h.smooth y hy).1)
    (h.smooth a hs).2.bijective_mfderiv
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : a ∈ ((𝓡∂ 1).prod (𝓡 2)).boundary (Icc (0 : ℝ) 1 × S.surface.carrier) := hb
  rw [ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc] at hb'
  rcases hb'.1 with h0 | h1
  · exact ha.1.ne' (congrArg Subtype.val h0)
  · exact ha.2.ne (congrArg Subtype.val h1)

/-- **The homeomorphism is a local diffeomorphism at the points between the ends.** -/
theorem isLocalDiffeomorphAt_homeomorph (h : IsGluingParam P glue N q δ)
    (h' : IsGluingParam P glue N' q' δ')
    {e : N.toBordismB.carrier → N'.toBordismB.carrier} (he : ∀ a, e (q a) = q' a)
    {a : Icc (0 : ℝ) 1 × S.surface.carrier} (ha : (a.1 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e (q a) := by
  obtain ⟨Φ, haΦ, hΦ⟩ := h.isLocalDiffeomorphAt ha
  obtain ⟨Φ', haΦ', hΦ'⟩ := h'.isLocalDiffeomorphAt ha
  refine ⟨Φ.symm.trans Φ', ⟨hΦ haΦ ▸ Φ.map_source haΦ, ?_⟩, fun x hx => ?_⟩
  · show Φ.toPartialEquiv.symm (q a) ∈ Φ'.source
    rw [hΦ haΦ]
    exact (Φ.left_inv haΦ).symm ▸ haΦ'
  · obtain ⟨hx1, hx2⟩ := hx
    have hx1' : x ∈ Φ.target := hx1
    show e x = Φ'.toPartialEquiv (Φ.toPartialEquiv.symm x)
    refine (?_ : e x = q' (Φ.toPartialEquiv.symm x)).trans (hΦ' hx2)
    rw [← he, hΦ (Φ.map_target hx1'), Φ.right_inv hx1']

end IsGluingParam

end DefectTQFT.FRS
