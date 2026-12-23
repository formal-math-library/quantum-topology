/-
A traced graph in changed charts of the tetrahedra.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Perturbation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.PushStep

/-!
# Traced graphs in changed charts

A graph traced in charts of the tetrahedra is traced in the charts composed with changes of
coordinates near the identity, together with their derivatives, and equal to it outside compact
parts of the open tetrahedra; the squares, the traces and the framings are taken back by the
inverse changes.

Route: a ribbon leaves its coupon across a base in the plane of the coupon, so in coordinates a
trace leaves its square in the same way, and traces of this kind stay traces under small changes.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_inverse_near`: inverses near the identity.
* `FieldTheoryResults.Orbifold.Rigidity.IsTracedBy.exists_port`: traces leave the squares across bases.
* `FieldTheoryResults.Orbifold.Rigidity.IsTracedBy.exists_perturb`: the graph in changed charts.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

/-- A change of coordinates near the identity with its derivative has such an inverse. -/
theorem exists_inverse_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → E} (hg : ContDiff ℝ 1 g) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hgε : ∀ y, ‖g y - y‖ ≤ ε ∧ ‖fderiv ℝ g y - ContinuousLinearMap.id ℝ E‖ ≤ ε) :
    ∃ k : E → E, ContDiff ℝ 1 k ∧ LeftInverse k g ∧ RightInverse k g ∧
      ∀ y, ‖k y - y‖ ≤ 2 * ε ∧ ‖fderiv ℝ k y - ContinuousLinearMap.id ℝ E‖ ≤ 2 * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hgε 0).1
  obtain ⟨k, hk, hl, hr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := 1) one_ne_zero
    (g := fun y => g y - y) (hg.sub contDiff_id) (c := 1 / 2)
    (by rw [← NNReal.coe_lt_coe]; norm_num) fun y => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      refine le_of_eq_of_le (congrArg norm ?_) (((hgε y).2.trans hε).trans (by norm_num))
      exact ((hg.differentiable one_ne_zero y).hasFDerivAt.sub (hasFDerivAt_id y)).fderiv
  have e : (fun y => y + (g y - y)) = g := funext fun y => by abel
  rw [e] at hl hr
  refine ⟨k, hk, hl, hr, fun y => ⟨?_, ?_⟩⟩
  · calc ‖k y - y‖ = ‖g (k y) - k y‖ := by rw [hr y, norm_sub_rev]
      _ ≤ 2 * ε := by linarith [(hgε (k y)).1]
  · set A := fderiv ℝ g (k y)
    set B := fderiv ℝ k y
    set I := ContinuousLinearMap.id ℝ E
    have hAB : A.comp B = I := by
      rw [← fderiv_comp y (hg.differentiable one_ne_zero _) (hk.differentiable one_ne_zero y),
        show g ∘ k = id from funext hr, fderiv_id]
    have h1 : B - I = -(A - I).comp B := by
      rw [ContinuousLinearMap.sub_comp, hAB, ContinuousLinearMap.id_comp, neg_sub]
    have h2 : ‖B - I‖ ≤ ε * ‖B‖ := by
      rw [h1, norm_neg]
      exact ((A - I).opNorm_comp_le B).trans (by gcongr; exact (hgε _).2)
    have h3 : ‖B‖ ≤ ‖B - I‖ + 1 :=
      (norm_le_norm_sub_add B I).trans (by gcongr; exact ContinuousLinearMap.norm_id_le)
    nlinarith [norm_nonneg B, norm_nonneg (B - I)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {z n : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
  {μ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ}

/-- **A trace leaves its square across a base** in the plane of the square. -/
theorem IsTracedBy.exists_port (hG : IsDualShape t G ribbonAt couponAt)
    (hT : IsTracedBy G ribbonAt couponAt T κ z n v μ)
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (T a) openTetrahedron)
    (hinj : ∀ a, InjOn (T a) openTetrahedron)
    (hbij : ∀ a, ∀ y ∈ openTetrahedron,
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a) y))
    (a : Fin (orbifoldSystem t).card × Fin 4) :
    ∃ (x p b : ℝ) (top : Bool), (x, level top) ∈ unitSquare ∧ 0 < b ∧
      z a 0 = κ a.1 (x, level top) ∧
      derivWithin (z a) (Icc 0 (v a)) 0 =
        fderivWithin ℝ (κ a.1) unitSquare (x, level top) (p, b * outward top) := by
  have h := hT.nonempty_nhd a
  set c := couponAt.symm (orbifoldTet t a.1)
  set r := legRibbon G ribbonAt a
  set e := G.diagram.graph.dir r == !(orbifoldSystem t).outgoing a
  set top := (orbifoldSystem t).outgoing a
  obtain ⟨xs, -, hxs, hall⟩ := G.diagram.legs_attached c top
  obtain ⟨x, hx, hat, ⟨p, b, hb, hvel⟩, -⟩ : ∃ x ∈ xs,
      IsLegAt (G.diagram.strand r) (G.diagram.framing r) (G.diagram.plaque c) e top x := by
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem (leg_mem hG.hasDualLegs a)
    refine ⟨xs[i]'(hall.length_eq ▸ hi), List.getElem_mem _, ?_⟩
    have h1 := List.forall₂_iff_get.1 hall
    have h2 := h1.2 i hi (hall.length_eq ▸ hi)
    simp only [List.get_eq_getElem] at h2
    have h3 : ∀ l : Fin G.diagram.graph.ribbons × Bool, l = (r, e) →
        IsLegAt (G.diagram.strand l.1) (G.diagram.framing l.1) (G.diagram.plaque c) l.2 top
          (xs[i]'(hall.length_eq ▸ hi)) →
        IsLegAt (G.diagram.strand r) (G.diagram.framing r) (G.diagram.plaque c) e top
          (xs[i]'(hall.length_eq ▸ hi)) := fun l hl => by
      subst hl
      exact id
    exact h3 _ hie h2
  set pos := (orbifoldSystem t).positive a.1
  set top' : Bool := if pos then top else !top
  set q : ℝ × ℝ := (x, level top)
  set q' : ℝ × ℝ := (x, level top')
  have hlev : ∀ β : Bool, level β ∈ Icc (0 : ℝ) 1 := fun β => by cases β <;> simp [level]
  have hq : q ∈ unitSquare := ⟨Ioo_subset_Icc_self (hxs x hx), hlev top⟩
  have hq' : q' ∈ unitSquare := ⟨Ioo_subset_Icc_self (hxs x hx), hlev top'⟩
  set σ : ℝ × ℝ → ℝ × ℝ := fun s => (s.1, if pos then s.2 else 1 - s.2)
  have hflip : ∀ β γ : Bool, (if β then level γ else 1 - level γ) = level (if β then γ else !γ) ∧
      (if β then 1 else -1) * outward γ = outward (if β then γ else !γ) := fun β γ => by
    cases β <;> cases γ <;> simp [level, outward]
  have hσq : σ q = q' := Prod.ext rfl (hflip pos top).1
  have hσ : MapsTo σ unitSquare unitSquare := fun s hs => by
    refine ⟨hs.1, ?_⟩
    simp only [σ]
    split
    · exact hs.2
    · exact ⟨by linarith [hs.2.2], by linarith [hs.2.1]⟩
  have hflipd : ∀ (β : Bool) (s : ℝ × ℝ),
      HasFDerivAt (fun s : ℝ × ℝ => (s.1, if β then s.2 else 1 - s.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((if β then (1 : ℝ) else -1) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) s := fun β s => by
    cases β
    · refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := s)).prodMk
        ((hasFDerivAt_const (1 : ℝ) s).sub (hasFDerivAt_snd (𝕜 := ℝ) (p := s)))).congr_fderiv ?_
      ext <;> simp
    · simpa using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := s)).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := s))
  -- the first point
  have hleg0 : legParam G ribbonAt a 0 = level e := by simp [legParam, e, r]
  have hμ0 : μ a 0 = 0 := (hT.parameter a).2.2.1
  have h0 : (0 : ℝ) ∈ Ico 0 (v a) := ⟨le_rfl, (hT.isLegTrace a).pos⟩
  have hpt : T a.1 (z a 0) = T a.1 (κ a.1 q') := by
    rw [hT.point h a 0 (Ico_subset_Icc_self h0) (by rw [hμ0]; exact one_pos), hμ0, hleg0,
      show G.diagram.strand (legRibbon G ribbonAt a) (level e) = G.diagram.plaque c q from hat,
      hT.coupon h a.1 q hq]
    exact congrArg (fun s => T a.1 (κ a.1 s)) hσq
  have hz0 : z a 0 = κ a.1 q' :=
    hinj a.1 ((hT.isLegTrace a).mem 0 h0) (hT.mem a.1 q' hq') hpt
  -- the first velocity
  obtain ⟨c₀, hc₀, hv0⟩ := hT.velocity h a 0 h0
  have hd : deriv (fun l => G.diagram.strand r (legParam G ribbonAt a l)) 0 =
      fderiv ℝ (G.diagram.plaque c) q (p, b * outward top) := by
    have h1 : HasDerivAt (legParam G ribbonAt a) (-outward e) 0 := by
      unfold legParam
      simpa [e, r] using ((hasDerivAt_id (0 : ℝ)).const_mul (outward e)).const_sub (level e)
    have h2 := ((G.diagram.strand_contDiff r).differentiable (by simp) _).hasDerivAt.scomp
      (0 : ℝ) h1
    rw [show (fun l => G.diagram.strand r (legParam G ribbonAt a l)) =
      G.diagram.strand r ∘ legParam G ribbonAt a from rfl, h2.deriv, hleg0, hvel,
      ← map_smul, ← map_smul, ← map_add]
    simp [q]
  have hu : UniqueDiffOn ℝ unitSquare :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  set w : ℝ × ℝ := (p, b * outward top)
  have hκd : HasFDerivWithinAt (κ a.1) (fderivWithin ℝ (κ a.1) unitSquare q') unitSquare q' :=
    ((hT.contDiffOn a.1 q' hq').differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hkey : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.plaque c q)
        (fderiv ℝ (G.diagram.plaque c) q w) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1) (κ a.1 q')
        (fderivWithin ℝ (κ a.1) unitSquare q'
          (p, (if pos then 1 else -1) * (b * outward top))) := by
    have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1) ((κ a.1 ∘ σ) q) := by
      rw [Function.comp_apply, hσq]
      exact ((hC1 a.1).contMDiffAt
        (isOpen_openTetrahedron.mem_nhds (hT.mem a.1 q' hq'))).mdifferentiableAt one_ne_zero
    have h1 := hTd.hasMFDerivAt.comp_hasMFDerivWithinAt q
      ((hσq.symm ▸ hκd).comp q (hflipd pos q).hasFDerivWithinAt hσ).hasMFDerivWithinAt
    have h2 := ((G.mdifferentiableAt_chart h
      (plaque_mem_nhd G c hq)).hasMFDerivAt.comp q
        (((G.diagram.plaque_contDiff c).differentiable (by simp)
          q).hasFDerivAt.hasMFDerivAt)).hasMFDerivWithinAt (s := unitSquare)
    have h3 := (h1.congr_of_eventuallyEq (f₁ := G.chart h ∘ G.diagram.plaque c)
      (eventually_nhdsWithin_of_forall fun s hs => hT.coupon h a.1 s hs) (hT.coupon h a.1 q hq))
    have h4 := congrArg (fun L => L w)
      ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu q hq)).eq h2 h3)
    simp only [Function.comp_apply] at h4
    rw [hσq] at h4
    exact h4
  refine ⟨x, c₀ * p, c₀ * b, top', hq', mul_pos hc₀ hb, hz0, ?_⟩
  refine (hbij a.1 _ (hT.mem a.1 q' hq')).injective ?_
  rw [hz0] at hv0
  refine hv0.trans ?_
  rw [hμ0, hleg0, show G.diagram.strand (legRibbon G ribbonAt a) (level e) = _ from hat]
  refine (congrArg (fun w' : ℝ × ℝ × ℝ =>
    c₀ • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.plaque c q) w' :
      EuclideanSpace ℝ (Fin (2 + 1)))) hd).trans ((congrArg (c₀ • ·) hkey).trans ?_)
  refine (map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1) (κ a.1 q')) c₀ _).symm.trans ?_
  refine congrArg _ ((map_smul (fderivWithin ℝ (κ a.1) unitSquare q') c₀ _).symm.trans
    (congrArg _ ?_))
  rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, ← (hflip pos top).2]
  congr 1
  ring

/-- Composed with a change of coordinates a map has at a moved point the derivative it had. -/
theorem mfderiv_comp_leftInverse {f : ℝ × ℝ × ℝ → W.carrier} {g k : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : Differentiable ℝ g) (hk : Differentiable ℝ k) (hr : RightInverse k g) {y : ℝ × ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f y) (w : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (f ∘ g) (k y) (fderiv ℝ k y w) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f y w := by
  have hy : g (k y) = y := hr y
  have hf' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (g (k y)) := by rwa [hy]
  rw [mfderiv_comp (k y) hf' (hg (k y)).mdifferentiableAt, mfderiv_eq_fderiv]
  show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (g (k y))) (fderiv ℝ g (k y) (fderiv ℝ k y w)) = _
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp y (hg _) (hk y),
    show g ∘ k = id from funext hr, fderiv_id]
  exact congrArg (fun x : ℝ × ℝ × ℝ => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f x :
    (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) w) hy

/-- **A traced graph in changed charts.**  For changes of coordinates of the tetrahedra that are
small with their derivatives and the identity outside given compact parts, the graph is traced in
the changed charts by the squares, traces and framings taken back. -/
theorem IsTracedBy.exists_perturb (hG : IsDualShape t G ribbonAt couponAt)
    (hT : IsTracedBy G ribbonAt couponAt T κ z n v μ)
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (T a) openTetrahedron)
    (hinj : ∀ a, InjOn (T a) openTetrahedron)
    (hbij : ∀ a, ∀ y ∈ openTetrahedron,
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a) y))
    {L : Fin (orbifoldSystem t).card → Set (ℝ × ℝ × ℝ)} (hL : ∀ a, IsCompact (L a))
    (hLo : ∀ a, L a ⊆ openTetrahedron) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ a, ContDiff ℝ 1 (g a)) → (∀ a, ∀ y ∉ L a, g a y = y) →
      (∀ a y, ‖g a y - y‖ ≤ ε ∧
        ‖fderiv ℝ (g a) y - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ ≤ ε) →
      ∃ k : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
        (∀ a, ContDiff ℝ 1 (k a) ∧ LeftInverse (k a) (g a) ∧ RightInverse (k a) (g a) ∧
          (∀ y ∉ L a, k a y = y) ∧ MapsTo (k a) openTetrahedron openTetrahedron) ∧
        IsTracedBy G ribbonAt couponAt (fun a => T a ∘ g a) (fun a => k a ∘ κ a)
          (fun a => k a.1 ∘ z a) (fun a u => fderiv ℝ (k a.1) (z a u) (n a u)) v μ := by
  choose x p b top hsq hb hz0 hd using fun a => hT.exists_port hG hC1 hinj hbij a
  have htr := fun a : Fin (orbifoldSystem t).card × Fin 4 =>
    (hT.isLegTrace a).exists_perturb (hT.contDiffOn a.1) (hT.upright a.1) (hsq a) (hb a) (hz0 a) (hd a)
      (hL a.1) (hLo a.1)
  have hup := fun a => exists_upright_perturb (hT.contDiffOn a) (hT.upright a)
  choose δ hδ hδsub using fun a =>
    (hL a).exists_cthickening_subset_open isOpen_openTetrahedron (hLo a)
  have htwice : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ε hε => ?_⟩
    · simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · exact mul_pos two_pos (mem_Ioi.1 hε)
  filter_upwards [htwice.eventually (eventually_all.2 htr),
    htwice.eventually (eventually_all.2 hup),
    htwice.eventually (eventually_all.2 fun a =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hδ a))),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with ε htr hup hεδ hε2 g hg hgL hgε
  choose k hk hkl hkr hkε using fun a => exists_inverse_near (hg a) (mem_Iio.1 hε2).le (hgε a)
  have hkL : ∀ a, ∀ y ∉ L a, k a y = y := fun a y hy => by
    conv_lhs => rw [← hgL a y hy]
    exact hkl a y
  have hko : ∀ a, MapsTo (k a) openTetrahedron openTetrahedron := fun a y hy => by
    by_cases hyL : y ∈ L a
    · refine hδsub a (Metric.mem_cthickening_of_dist_le _ y (δ a) _ hyL ?_)
      rw [dist_eq_norm]
      exact (hkε a y).1.trans (mem_Iio.1 (hεδ a)).le
    · rwa [hkL a y hyL]
  have hTd : ∀ a, ∀ y ∈ openTetrahedron,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a) y := fun a y hy =>
    ((hC1 a).contMDiffAt (isOpen_openTetrahedron.mem_nhds hy)).mdifferentiableAt one_ne_zero
  refine ⟨k, fun a => ⟨hk a, hkl a, hkr a, hkL a, hko a⟩,
    { contDiffOn := fun a => (hk a).comp_contDiffOn (hT.contDiffOn a)
      mem := fun a q hq => hko a (hT.mem a q hq)
      upright := fun a => hup a (k a) (hk a) fun y => (hkε a y).2
      coupon := fun h a q hq => ?_
      isLegTrace := fun a => htr a (k a.1) (hk a.1) (hkL a.1) (hkε a.1)
      crossing := hT.crossing
      free := hT.free
      parameter := hT.parameter
      parameter_eq := hT.parameter_eq
      point := fun h a l hl hμ => ?_
      velocity := fun h a l hl => ?_
      framing := fun h a l hl => ?_ }⟩
  · exact (hT.coupon h a q hq).trans (congrArg (T a) (hkr a _).symm)
  · exact (congrArg (T a.1) (hkr a.1 _)).trans (hT.point h a l hl hμ)
  · obtain ⟨r, hr, e⟩ := hT.velocity h a l hl
    refine ⟨r, hr, ?_⟩
    have hd : derivWithin (k a.1 ∘ z a) (Icc 0 (v a)) l =
        fderiv ℝ (k a.1) (z a l) (derivWithin (z a) (Icc 0 (v a)) l) :=
      (((hk a.1).differentiable one_ne_zero (z a l)).hasFDerivAt.comp_hasDerivWithinAt l
        (((hT.isLegTrace a).contDiffOn.differentiableOn one_ne_zero) l
          (Ico_subset_Icc_self hl)).hasDerivWithinAt).derivWithin
            (uniqueDiffOn_Icc (hT.isLegTrace a).pos l (Ico_subset_Icc_self hl))
    refine ((congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1 ∘ g a.1) (k a.1 (z a l)))
      hd).trans ?_).trans e
    exact mfderiv_comp_leftInverse ((hg a.1).differentiable one_ne_zero)
      ((hk a.1).differentiable one_ne_zero) (hkr a.1) (hTd a.1 _ ((hT.isLegTrace a).mem l hl)) _
  · exact (mfderiv_comp_leftInverse ((hg a.1).differentiable one_ne_zero)
      ((hk a.1).differentiable one_ne_zero) (hkr a.1) (hTd a.1 _ ((hT.isLegTrace a).mem l hl)) _).trans
      (hT.framing h a l hl)

end FieldTheoryResults.Orbifold.Rigidity

end
