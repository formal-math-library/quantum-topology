/-
Changing the width of the coupons of a gluing cobordism.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapCoord
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingMarks
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingUnique.Quotient
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.MeridianStretch
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameChart
import Canon.Lemmas.DefectTQFT.Manifold.SlabPush

/-!
# Coupons of any width

A gluing cobordism has parametrisations with coupons of every width: above height `11/16` the caps
are stretched along their meridians, alike in both caps of a pair.

## Main results

* `DefectTQFT.FRS.IsGluingParam.exists_stretch`: the parametrisation of a given width.
-/

open CategoryTheory DGGPR RibbonGraphB Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C}

namespace ArcPairs

variable (P : ArcPairs S)

/-- An isotopy of the plane supported in the unit disc runs in all caps at once. -/
theorem exists_capIsotopy
    (κ : Clasper.SupportedIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hκ : κ.support ⊆ Metric.ball 0 1) :
    ∃ θ : Clasper.SupportedIsotopy (𝓡 2) S.surface.carrier, θ.support ⊆ P.openCaps ∧
      ∀ s i b, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        θ.toFun s (P.capCoord i b w) = P.capCoord i b (κ.toFun s w) ∧
        θ.invFun s (P.capCoord i b w) = P.capCoord i b (κ.invFun s w) := by
  classical
  have hpush : ∀ ib : Fin P.num × Bool, ∃ ψ : Clasper.SupportedIsotopy (𝓡 2) S.surface.carrier,
      ψ.support = P.capCoord ib.1 ib.2 '' κ.support ∧
      ∀ s, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ψ.toFun s (P.capCoord ib.1 ib.2 w) = P.capCoord ib.1 ib.2 (κ.toFun s w) := fun ib => by
    obtain ⟨ψ, h1, h2, -⟩ := κ.exists_push Metric.isOpen_ball
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (fun w hw => (contMDiffAt_capCoord hw).contMDiffWithinAt) (injOn_capCoord ib.1 ib.2)
      (fun w hw => (isLocalDiffeomorphAt_capCoord hw).bijective_mfderiv (by simp)) hκ
    exact ⟨ψ, h1, h2⟩
  choose ψ hψs hψ using hpush
  have hd : Pairwise fun j k => Disjoint (ψ j).support (ψ k).support := fun j k hjk => by
    refine disjoint_left.2 fun x hj hk => ?_
    rw [hψs] at hj hk
    obtain ⟨w, hw, rfl⟩ := hj
    obtain ⟨w', hw', e⟩ := hk
    obtain ⟨h1, h2, -⟩ := (capCoord_eq_iff (hκ hw') (hκ hw)).1 e
    exact hjk (Prod.ext h1 h2).symm
  obtain ⟨θ, hθs, hθ⟩ := Clasper.SupportedIsotopy.exists_disjointUnion ψ hd
  have hto : ∀ s i b, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      θ.toFun s (P.capCoord i b w) = P.capCoord i b (κ.toFun s w) := fun s i b w hw => by
    by_cases hs : w ∈ κ.support
    · rw [hθ (i, b) _ (hψs _ ▸ mem_image_of_mem _ hs) s]
      exact hψ (i, b) s w hw
    · rw [κ.fixed s w hs, θ.fixed]
      rw [hθs]
      simp only [mem_iUnion, not_exists, hψs]
      rintro ⟨j, c⟩ ⟨w', hw', e⟩
      obtain ⟨-, -, rfl⟩ := (capCoord_eq_iff (hκ hw') hw).1 e
      exact hs hw'
  refine ⟨θ, ?_, fun s i b w hw => ⟨hto s i b w hw, ?_⟩⟩
  · rw [hθs]
    refine iUnion_subset fun ib => ?_
    rw [hψs]
    rintro _ ⟨w, hw, rfl⟩
    exact capCoord_mem_openCaps (hκ hw)
  · have hw' : κ.invFun s w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      by_cases hs : w ∈ κ.support
      · exact hκ (κ.mapsTo_support_inv s hs)
      · rwa [κ.inv_fixed s hs]
    conv_lhs => rw [← κ.right_inv s w, ← hto s i b _ hw', θ.left_inv]

/-- The rims miss the open caps. -/
theorem notMem_openCaps_of_equator {i : Fin P.num} {b : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ hemisphere b) (h0 : p.2.2 = 0) : P.cap i b p ∉ P.openCaps := by
  simp only [openCaps, mem_iUnion, not_exists]
  rintro j c ⟨p', ⟨hp', hne⟩, e⟩
  obtain ⟨-, -, rfl⟩ := P.cap_injective j i c b p' p hp' hp e
  exact hne h0

/-- A map which moves both caps of each pair alike in the plane respects the identification. -/
theorem identified_map {g : S.surface.carrier → S.surface.carrier}
    {k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hk : MapsTo k (Metric.ball 0 1) (Metric.ball 0 1)) (hfix : ∀ s ∉ P.openCaps, g s = s)
    (hg : ∀ i b, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      g (P.capCoord i b w) = P.capCoord i b (k w))
    {x y : S.surface.carrier} (h : P.Identified x y) : P.Identified (g x) (g y) := by
  obtain ⟨i, p, hp, h⟩ := h
  obtain ⟨p', hp', e1, e2⟩ : ∃ p' ∈ hemisphere true, g (P.cap i true p) = P.cap i true p' ∧
      g (P.cap i false (flipZ p)) = P.cap i false (flipZ p') := by
    by_cases h0 : p.2.2 = 0
    · exact ⟨p, hp, hfix _ (P.notMem_openCaps_of_equator hp h0),
        hfix _ (P.notMem_openCaps_of_equator (flipZ_mem hp) (by simp [flipZ, h0]))⟩
    · obtain ⟨w, hw, rfl⟩ := exists_capPoint_eq hp h0
      refine ⟨capPoint true (k w), (capPoint_mem (hk hw)).1, hg i true w hw, ?_⟩
      rw [flipZ_capPoint, flipZ_capPoint]
      exact hg i false w hw
  refine ⟨i, p', hp', h.imp (fun h => ?_) fun h => ?_⟩
  · rw [h.1, h.2]; exact ⟨e1, e2⟩
  · rw [h.1, h.2]; exact ⟨e1, e2⟩

end ArcPairs

/-- The time of the stretch at a height: `0` up to `5 / 8`, `1` from `11 / 16` on. -/
private def stretchTime (t : ℝ) : ℝ :=
  Real.smoothTransition (16 * t - 10)

private theorem stretchTime_of_le {t : ℝ} (h : t ≤ 5 / 8) : stretchTime t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem stretchTime_of_ge {t : ℝ} (h : 11 / 16 ≤ t) : stretchTime t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A transported tangent vector has the same coordinates. -/
private theorem transport_vec {x y : S.surface.carrier} (e : x = y) (v : TangentSpace (𝓡 2) x) :
    ((e ▸ v : TangentSpace (𝓡 2) y) : EuclideanSpace ℝ (Fin 2)) = v := by
  subst e
  rfl

namespace IsGluingParam

variable {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T}
  {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier} {δ : ℝ}

/-- **Coupons of any width.** -/
theorem exists_stretch (h : IsGluingParam P glue N q δ)
    (hmarks : ∀ p ∈ S.marks, p.pt ∈ P.closedCaps → p.pt ∈ P.centres)
    {δ' : ℝ} (hδ' : δ' ∈ Ioo (0 : ℝ) 1) :
    ∃ q', IsGluingParam P glue N q' δ' := by
  have hδ := h.width
  obtain ⟨κ, φ, hκ, hκ0, hκd, hφm, hφc, hφa, hφn, hκφ⟩ :=
    exists_meridianStretch (a := δ' / 2) (b := δ / 2)
      ⟨by linarith [hδ'.1], by linarith [hδ'.2]⟩ ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  obtain ⟨θ, hθs, hθ⟩ := P.exists_capIsotopy κ hκ
  have hτ : ContDiff ℝ ∞ stretchTime :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hfst : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      fun z : ℝ × S.surface.carrier => stretchTime z.1 := hτ.contMDiff.comp contMDiff_fst
  let Φ : (ℝ × S.surface.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × S.surface.carrier) :=
    { toFun := fun z => (z.1, θ.toFun (stretchTime z.1) z.2)
      invFun := fun z => (z.1, θ.invFun (stretchTime z.1) z.2)
      left_inv := fun z => Prod.ext rfl (θ.left_inv _ _)
      right_inv := fun z => Prod.ext rfl (θ.right_inv _ _)
      contMDiff_toFun :=
        contMDiff_fst.prodMk (θ.contMDiff_toFun.comp (hfst.prodMk contMDiff_snd))
      contMDiff_invFun :=
        contMDiff_fst.prodMk (θ.contMDiff_invFun.comp (hfst.prodMk contMDiff_snd)) }
  obtain ⟨Ψ, hΨ⟩ := exists_diffeomorph_slab Φ fun z => Iff.rfl
  have hΨ1 : ∀ a, (Ψ a).1 = a.1 := fun a => Subtype.ext (hΨ a).1
  have hΨ2 : ∀ a, (Ψ a).2 = θ.toFun (stretchTime a.1) a.2 := fun a => (hΨ a).2
  have hΨlow : ∀ a, (a.1 : ℝ) ≤ 5 / 8 → Ψ a = a := fun a ha =>
    Prod.ext (hΨ1 a) (by rw [hΨ2, stretchTime_of_le ha, θ.map_zero])
  have hfix : ∀ s, ∀ x ∉ P.openCaps, θ.toFun s x = x ∧ θ.invFun s x = x := fun s x hx =>
    ⟨θ.fixed s x fun h' => hx (hθs h'), θ.inv_fixed s fun h' => hx (hθs h')⟩
  have h1 : ∀ x, (Ψ (⟨1, right_mem_Icc.2 zero_le_one⟩, x)).2 = θ.toFun 1 x := fun x => by
    rw [hΨ2, stretchTime_of_ge (by norm_num)]
  have hident : ∀ x y, P.Identified (θ.toFun 1 x) (θ.toFun 1 y) ↔ P.Identified x y := fun x y => by
    have hmaps : MapsTo (κ.toFun 1) (Metric.ball 0 1) (Metric.ball 0 1) ∧
        MapsTo (κ.invFun 1) (Metric.ball 0 1) (Metric.ball 0 1) := by
      constructor <;> intro w hw <;> by_cases hs : w ∈ κ.support
      exacts [hκ (κ.mapsTo_support 1 hs), by rwa [κ.fixed 1 w hs],
        hκ (κ.mapsTo_support_inv 1 hs), by rwa [κ.inv_fixed 1 hs]]
    refine ⟨fun h' => ?_, P.identified_map hmaps.1 (fun s hs => (hfix 1 s hs).1)
      fun i b w hw => (hθ 1 i b w hw).1⟩
    have := P.identified_map hmaps.2 (fun s hs => (hfix 1 s hs).2)
      (fun i b w hw => (hθ 1 i b w hw).2) h'
    rwa [θ.left_inv, θ.left_inv] at this
  refine ⟨q ∘ Ψ, h.comp Ψ Φ hΨ (fun z => Φ.mdifferentiable (by simp) z)
    (preserves_of_eq_self_middle Ψ fun a ha => ?_) (fun a ha => hΨlow a (by rw [ha]; norm_num))
    (fun a => by rw [hΨ1]) (fun s hs => Prod.ext (hΨ1 _) ((h1 s).trans (hfix 1 s hs).1))
    (fun x y => by rw [h1, h1]; exact hident x y) (fun p hp => ?_) hδ' fun i => ?_⟩
  · filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show ((a.1 : ℝ)) < 5 / 8 by rw [ha]; norm_num))] with x hx
    exact hΨlow x (le_of_lt hx)
  · -- the lines over the marked points
    have hθp : ∀ s, θ.toFun s p.pt = p.pt ∧
        ∃ b > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) (θ.toFun s) p.pt p.vec :
          EuclideanSpace ℝ (Fin 2)) = b • (p.vec : EuclideanSpace ℝ (Fin 2)) := fun s => by
      by_cases hc : p.pt ∈ P.closedCaps
      · obtain ⟨⟨i, b⟩, hib⟩ := hmarks p hp hc
        have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
        have hpt : p.pt = P.capCoord i b 0 := (P.capCoord_zero i b).symm ▸ hib.symm
        obtain ⟨m, hm, hmS, -, -, a, ha, hmv⟩ := P.mark i b
        have hpm : p = m := S.injOn_pt hp hmS (hib.symm.trans hm.symm)
        have hfixed : θ.toFun s p.pt = p.pt := by rw [hpt, (hθ s i b 0 h0).1, hκ0]
        refine ⟨hfixed, 1, one_pos, ?_⟩
        have hv : (p.vec : EuclideanSpace ℝ (Fin 2)) = a •
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (P.capCoord i b) 0
              (EuclideanSpace.single 1 1) : EuclideanSpace ℝ (Fin 2)) := by
          rw [ArcPairs.mfderiv_capCoord_zero]
          subst hpm
          exact (transport_vec hm p.vec).symm.trans hmv
        have hc' := (ArcPairs.contMDiffAt_capCoord (i := i) (b := b) h0).mdifferentiableAt
          (by simp)
        have hθd : ∀ x, MDifferentiableAt (𝓡 2) (𝓡 2) (θ.toFun s) x := fun x =>
          ((θ.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
            (by simp)) x
        have hκs : DifferentiableAt ℝ (κ.toFun s) 0 :=
          (((κ.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)).contDiff)).differentiable
            (by simp) 0
        have e1 : (θ.toFun s ∘ P.capCoord i b) =ᶠ[𝓝 0] (P.capCoord i b ∘ κ.toFun s) :=
          eventually_of_mem (Metric.isOpen_ball.mem_nhds h0) fun w hw => (hθ s i b w hw).1
        have e2 := e1.mfderiv_eq (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (I' := 𝓡 2)
        rw [mfderiv_comp 0 (hθd _) hc', mfderiv_comp 0 (by rw [hκ0]; exact hc')
          hκs.mdifferentiableAt] at e2
        have e3 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
          L (EuclideanSpace.single 1 1)) e2
        have e4 : (mfderiv (𝓡 2) (𝓡 2) (θ.toFun s) (P.capCoord i b 0) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (P.capCoord i b) 0
              (EuclideanSpace.single 1 1)) =
            mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (P.capCoord i b) (κ.toFun s 0)
              (fderiv ℝ (κ.toFun s) 0 (EuclideanSpace.single 1 1)) := by
          refine e3.trans ?_
          rw [mfderiv_eq_fderiv]
          rfl
        rw [hκd, hκ0] at e4
        rw [← hpt] at e4
        rw [one_smul, hv]
        exact (ContinuousLinearMap.map_smul
          (mfderiv (𝓡 2) (𝓡 2) (θ.toFun s) p.pt :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) a _).trans
          (congrArg (a • ·) e4)
      · have hn : p.pt ∉ θ.support := fun h' =>
          hc (P.openCaps_subset_closedCaps (hθs h'))
        have e : θ.toFun s =ᶠ[𝓝 p.pt] id :=
          eventually_of_mem (θ.isCompact_support.isClosed.isOpen_compl.mem_nhds hn)
            fun x hx => θ.fixed s x hx
        refine ⟨θ.fixed s _ hn, 1, one_pos, ?_⟩
        rw [e.mfderiv_eq, mfderiv_id, one_smul]
        rfl
    exact ⟨id, bijOn_id _, fun v _ => ⟨Eventually.of_forall fun t => Prod.ext rfl (hθp _).1,
      ⟨1, one_pos, hasDerivAt_id v⟩, (hθp (stretchTime v)).2⟩⟩
  · -- the coupons
    have hmem : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → φ (δ' * (x - 1 / 2)) / δ + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
      intro x hx
      have l1 := hφm.monotone (show -(δ' / 2) ≤ δ' * (x - 1 / 2) by nlinarith [hx.1, hδ'.1])
      have l2 := hφm.monotone (show δ' * (x - 1 / 2) ≤ δ' / 2 by nlinarith [hx.2, hδ'.1])
      rw [hφn] at l1
      rw [hφa] at l2
      have e1 : φ (δ' * (x - 1 / 2)) / δ ≤ 1 / 2 := by rw [div_le_iff₀ hδ.1]; linarith
      have e2 : -(1 / 2) ≤ φ (δ' * (x - 1 / 2)) / δ := by rw [le_div_iff₀ hδ.1]; linarith
      constructor <;> linarith
    set ρ₀ : unitSquare → unitSquare := fun a => ⟨(φ (δ' * ((a : ℝ × ℝ).1 - 1 / 2)) / δ + 1 / 2,
      (a : ℝ × ℝ).2), hmem _ a.2.1, a.2.2⟩
    have hρc : Continuous ρ₀ :=
      ((((hφc.comp ((continuous_const.mul ((continuous_fst.comp continuous_subtype_val).sub
        continuous_const)))).div_const δ).add continuous_const).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    have hρb : Bijective ρ₀ := by
      refine ⟨fun a a' e => ?_, fun a => ?_⟩
      · have e1 := congrArg (fun z : unitSquare => (z : ℝ × ℝ).1) e
        have e2 := congrArg (fun z : unitSquare => (z : ℝ × ℝ).2) e
        simp only [ρ₀, add_left_inj, div_left_inj' hδ.1.ne'] at e1 e2
        exact Subtype.ext (Prod.ext (by
          have := mul_left_cancel₀ hδ'.1.ne' (hφm.injective e1)
          linarith) e2)
      · obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc (show -(δ' / 2) ≤ δ' / 2 by linarith [hδ'.1])
          hφc.continuousOn (show δ * ((a : ℝ × ℝ).1 - 1 / 2) ∈ Icc (φ (-(δ' / 2))) (φ (δ' / 2)) by
            rw [hφn, hφa]
            constructor <;> nlinarith [a.2.1.1, a.2.1.2, hδ.1])
        refine ⟨⟨(x / δ' + 1 / 2, (a : ℝ × ℝ).2), ⟨?_, ?_⟩, a.2.2⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
        · have : -(1 / 2) ≤ x / δ' := by rw [le_div_iff₀ hδ'.1]; linarith [hx.1]
          linarith
        · have : x / δ' ≤ 1 / 2 := by rw [div_le_iff₀ hδ'.1]; linarith [hx.2]
          linarith
        · show φ (δ' * (x / δ' + 1 / 2 - 1 / 2)) / δ + 1 / 2 = _
          rw [add_sub_cancel_right, mul_div_cancel₀ _ hδ'.1.ne', hxe,
            mul_div_cancel_left₀ _ hδ.1.ne']
          ring
    have : CompactSpace unitSquare := isCompact_iff_compactSpace.1
      (isCompact_Icc.prod isCompact_Icc)
    refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρ₀ hρb) hρc, fun a => ?_,
      fun a => ⟨Iff.rfl, Iff.rfl⟩, fun a a' _ _ hle => ?_⟩
    · set x := δ' * ((a : ℝ × ℝ).1 - 1 / 2) with hxdef
      have hx2 : x ^ 2 < 1 := by
        have : |x| ≤ 1 / 2 := abs_le.2 (by
          constructor <;> nlinarith [a.2.1.1, a.2.1.2, hδ'.1, hδ'.2])
        nlinarith [sq_abs x, abs_nonneg x]
      have hw : (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1 :=
        mem_ball_of_sq_add_sq_lt_one (by simpa using hx2)
      have hcap : ∀ b y, P.cap i b (y, 0, (if b then 1 else -1) * Real.sqrt (1 - y ^ 2)) =
          P.capCoord i b !₂[y, 0] := fun b y => by
        rw [ArcPairs.capCoord, capPoint]
        cases b <;> simp [side]
      have hmove : ∀ (b : Bool) (t : ℝ), 3 / 4 ≤ t → t ≤ 1 →
          Ψ (projIcc 0 1 zero_le_one t,
            P.cap i b (x, 0, (if b then 1 else -1) * Real.sqrt (1 - x ^ 2))) =
          (projIcc 0 1 zero_le_one t,
            P.cap i b (φ x, 0, (if b then 1 else -1) * Real.sqrt (1 - φ x ^ 2))) := by
        intro b t ht ht'
        refine Prod.ext (hΨ1 _) ?_
        rw [hΨ2, projIcc_of_mem zero_le_one ⟨by linarith, ht'⟩, stretchTime_of_ge (by linarith),
          hcap, (hθ 1 i b _ hw).1, hκφ, hcap]
      have hx' : δ * (φ (δ' * ((a : ℝ × ℝ).1 - 1 / 2)) / δ + 1 / 2 - 1 / 2) = φ x := by
        rw [add_sub_cancel_right, mul_div_cancel₀ _ hδ.1.ne']
      show P.couponSquare (q ∘ Ψ) δ' i a = P.couponSquare q δ i (ρ₀ a)
      simp only [ArcPairs.couponSquare, ← hxdef, Function.comp_apply]
      simp only [ρ₀, hx']
      split_ifs with hle
      · have := hmove false (3 / 4 + (a : ℝ × ℝ).2 / 2) (by linarith [a.2.2.1]) (by linarith)
        simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at this
        rw [this]
      · have := hmove true (1 - ((a : ℝ × ℝ).2 - 1 / 2) / 2) (by linarith [a.2.2.2])
          (by linarith [not_le.1 hle])
        simp only [↓reduceIte, _root_.one_mul] at this
        rw [this]
    · have e := hφm.monotone (mul_le_mul_of_nonneg_left
        (sub_le_sub_right hle (1 / 2 : ℝ)) hδ'.1.le)
      show φ _ / δ + 1 / 2 ≤ φ _ / δ + 1 / 2
      linarith [div_le_div_of_nonneg_right e hδ.1.le]

end IsGluingParam

end DefectTQFT.FRS

end
