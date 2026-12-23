/-
The sphere marking of a model of a setting, with its letters.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.StateSpace.ModelLetters
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.StateSpace.ModelPlane
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.StateSpace.SystemModel
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.Surgery.SphereMarking

/-!
# The marking of a model

An orientation-preserving diffeomorphism of the standard surface onto the surface of a setting
that carries the curves across the holes to the lower system and circles round the holes to the
upper one takes the standard letters of the model to a sphere marking: the curves across the holes
bound discs below, the circles round them discs above, and at the last hole the two cross
positively.

## Main results

* `ConjectureProofs.Semiclassical.exists_modelMarking_of_dies`, `exists_modelMarking`.
* `ConjectureProofs.Semiclassical.exists_isSphereMarking`: every setting has a sphere marking.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval Real
open Path.Homotopic.Quotient (mk)

namespace ConjectureProofs.Semiclassical

open Canon Canon.LayeredSetting Canon.CharacterVariety Canon.CharacterVariety.HandlebodyDensity
open Canon.HandlebodyProfile Canon.StandardSurface Canon.RegularFunction
open Canon.Skein.Torus (planeOrientation planeManifoldOrientation preservesOrientation_of_det)

variable {g : ℕ} (s : LayeredSetting g)
  {Ψ : HandlebodyProfile.Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ s.surface.carrier}

/-- Curves that go to the lower system bound discs below. -/
theorem exists_lowDisc {c : SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g)} {k : Fin g}
    (hc : Ψ '' c.range = (s.low.curve k).range) :
    ∃ D : ℂ → SphereThree, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ closure (sphereSide s)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) =
        levelHomeomorph s (Ψ (c t)) := by
  obtain ⟨d, hd1, hd2, hd3, hd4, hd5⟩ :=
    boundsSmoothDiscIn_toSphereThree (s.boundsDiscIn_low k) (image_lowSide_subset s)
  obtain ⟨D, hD, hDs, hDt⟩ := (isSideCollar_sphereSide s).exists_coreDisc s.surface.orientation
    (c.mapDiffeomorph Ψ) ⟨d, hd1, hd2, hd3, by
      refine hd4.trans ((image_comp _ _ _).symm.trans ?_)
      exact congrArg _
        ((SimpleClosedCurve.range_mapDiffeomorph _ _).trans hc).symm, hd5⟩
  exact ⟨D, hD, hDs, fun t => (hDt t).trans (coe_levelHomeomorph s _).symm⟩

/-- The circle of middle radius round a hole misses the circles of inner radius. -/
theorem sqDist_rangeCurve_ne {k : ℕ} (hk : k < g) (t : ℝ) (j : ℕ) :
    sqDist j (j + 1) (plane (rangeCurve g k.lt_succ_self hk t)) ≠ innerRadius j (j + 1) ^ 2 := by
  intro e
  have hs := Real.sin_sq_add_cos_sq (2 * π * t)
  have hl := Real.neg_one_le_cos (2 * π * t)
  have hu := Real.cos_le_one (2 * π * t)
  simp [plane, incl_rangeCurve, rangePoint, rangePlane, sqDist, centreBetween, middleRadius,
    innerRadius, outerRadius] at e
  rcases lt_trichotomy k j with h | rfl | h
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith
  · nlinarith
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    nlinarith

/-- Circles round the holes bound discs above when their parallels go to the upper system. -/
theorem exists_highDisc
    (hhigh : ∀ k : Fin g, Ψ '' {p | 0 < incl p 2 ∧ sqDist k ((k : ℕ) + 1) (plane p) =
      innerRadius k ((k : ℕ) + 1) ^ 2} = (s.high.curve k).range) {k : ℕ} (hk : k < g) :
    ∃ D : ℂ → SphereThree, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ (sphereSide s)ᶜ) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) =
        levelHomeomorph s (Ψ (rangeCurve g k.lt_succ_self hk t)) := by
  have := s.connectedSpace
  have hV := (isSideCollar_sphereSide s).turn
  let ρ : SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g) :=
    rangeCurve g k.lt_succ_self hk
  obtain ⟨D, hD, hDs, hDt⟩ := s.high.exists_disc_of_disjoint
    (f := fun p => toSphereThree (s.collar.toFun (p, -(0 : ℝ))))
    (s := closure (closure (sphereSide s))ᶜ) (s.collar.continuous_level (-0))
    (fun p => (hV.zero_mem_closure_diff p).1)
    (fun j => IsSideCollar.exists_coreDisc hV s.surface.orientation (s.high.curve j) (by
      have h := boundsSmoothDiscIn_toSphereThree (s.boundsDiscIn_high j)
        (image_compl_closure_lowSide_subset s)
      rw [← image_comp] at h
      refine (congrArg (BoundsSmoothDiscIn _) (image_congr fun p _ => ?_)).mpr h
      simp only [neg_zero]
      rfl))
    (γ := ρ.mapDiffeomorph Ψ) (fun j => by
      rw [SimpleClosedCurve.range_mapDiffeomorph, ← hhigh j]
      refine disjoint_image_of_injective Ψ.injective (disjoint_left.2 ?_)
      rintro _ ⟨-, h⟩ ⟨t, rfl⟩
      exact sqDist_rangeCurve_ne hk t j h)
  refine ⟨D, hD, fun z hz => (isSideCollar_sphereSide s).closure_compl_closure ▸ hDs z hz,
    fun t => ?_⟩
  rw [hDt t, neg_zero, coe_levelHomeomorph]
  rfl

/-- A plane run backwards along both axes keeps the orientation. -/
theorem preservesOrientationAt_neg_plane (v : ℝ × ℝ) :
    PreservesOrientationAt planeManifoldOrientation planeManifoldOrientation
      (fun w : ℝ × ℝ => -w) v := by
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ _).toLinearMap
    planeOrientation planeOrientation
  rw [differential, mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_fun_id]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The loops of a handle of the model, run backwards, cross positively. -/
theorem crossesPositively_modelLoops
    (hΨ : IsOrientationPreserving (StandardCollar.orientation g) s.surface.orientation Ψ)
    {k : ℕ} (hk : k < g) {γ η : SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g)} {u₀ t₀ : ℝ}
    (hγ : ∀ r, γ r = arcCurve g true hk (r + t₀))
    (hη : ∀ r, η r = rangeCurve g k.lt_succ_self hk (r + u₀)) (h0 : γ 0 = η 0)
    (e : HandlebodyProfile.Surface g ≃ₜ ↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ))
    (he : ∀ p, e p = levelHomeomorph s (Ψ p)) {la lb : Path (γ 0) (γ 0)}
    (hla : ∀ t : I, la t = γ t) (hlb : ∀ t : I, lb t = η t) :
    CrossesPositively orientedSphereThree.orientation (lb.map e.continuous).symm
      (la.map e.continuous).symm := by
  obtain ⟨f, hf, hf0, hfd, hfo, hax⟩ := exists_positiveHandlePlane hk hγ hη h0
  set N : ℝ × ℝ → ℝ × ℝ := fun w => -w
  have hN0 : N (0, 0) = (0, 0) := by simp [N]
  have hΨd : MDifferentiableAt (𝓡 2) (𝓡 2) Ψ (f (N (0, 0))) := Ψ.mdifferentiable (by simp) _
  have hNd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) N (0, 0) :=
    (differentiableAt_id.neg).mdifferentiableAt
  have hfd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (N (0, 0)) := by rwa [hN0]
  have hfN : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (f ∘ N) (0, 0) := hfd'.comp _ hNd
  have hfNo : PreservesOrientationAt planeManifoldOrientation (StandardCollar.orientation g)
      (f ∘ N) (0, 0) :=
    (hN0.symm ▸ hfo).comp (preservesOrientationAt_neg_plane _) hfd' hNd
  have hΨo : PreservesOrientationAt (StandardCollar.orientation g) s.surface.orientation Ψ
      ((f ∘ N) (0, 0)) := hΨ _
  obtain ⟨φ, hφ, ho, hU, hV, hφf⟩ := exists_sideChart s (f := Ψ ∘ (f ∘ N))
    (Ψ.toHomeomorph.isOpenEmbedding.comp (hf.comp (Homeomorph.neg (ℝ × ℝ)).isOpenEmbedding))
    (MDifferentiableAt.comp (g := Ψ) (0, 0) hΨd hfN)
    (PreservesOrientationAt.comp (g := Ψ) hΨo hfNo hΨd hfN)
  have key : ∀ a b : ℝ, (e (f (a, b)) : SphereThree) = φ !₂[-a, -b, 0] := fun a b => by
    rw [hφf, he]
    simp [N]
  refine ⟨φ, hφ, ho, hU, hV, ?_, ?_⟩
  · have h := key 0 0
    rw [hf0, neg_zero, show (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 by
      ext i; fin_cases i <;> simp] at h
    exact h.symm
  have h1 : Tendsto (fun t : I => (t : ℝ)) (𝓝 0) (𝓝 0) :=
    continuous_subtype_val.tendsto' (0 : I) 0 rfl
  have h2 : Tendsto (fun t : I => -(t : ℝ)) (𝓝 0) (𝓝 0) :=
    continuous_subtype_val.neg.tendsto' (0 : I) 0 (by simp)
  filter_upwards [nhdsWithin_le_nhds (h1.eventually hax),
    nhdsWithin_le_nhds (h2.eventually hax), self_mem_nhdsWithin] with t h1 h2 ht
  have ht' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm)
  obtain ⟨⟨p1, hp1, hpe1⟩, q1, hq1, hqe1⟩ := h1 ht'.ne'
  obtain ⟨⟨p2, hp2, hpe2⟩, q2, hq2, hqe2⟩ := h2 (neg_ne_zero.2 ht'.ne')
  have hσ : ∀ (δ : SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g)) (r : I),
      δ ((σ r : I) : ℝ) = δ (-(r : ℝ)) := fun δ r => by
    rw [unitInterval.coe_symm_eq, sub_eq_neg_add]
    exact δ.periodic _
  have h3 : ∀ a : ℝ, (!₂[a, 0, 0] : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 a :=
    fun a => by ext i; fin_cases i <;> simp
  have h4 : ∀ a : ℝ, (!₂[0, a, 0] : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 1 a :=
    fun a => by ext i; fin_cases i <;> simp
  refine ⟨⟨-p2, by nlinarith, ?_⟩, ⟨-p1, by nlinarith, ?_⟩, ⟨-q2, by nlinarith, ?_⟩,
    ⟨-q1, by nlinarith, ?_⟩⟩
  · show (e (lb (σ t)) : SphereThree) = _
    rw [hlb, hσ, hpe2, key, neg_zero, h3]
  · show (e (lb (σ (σ t))) : SphereThree) = _
    rw [unitInterval.symm_symm, hlb, hpe1, key, neg_zero, h3]
  · show (e (la (σ t)) : SphereThree) = _
    rw [hla, hσ, hqe2, key, neg_zero, h4]
  · show (e (la (σ (σ t))) : SphereThree) = _
    rw [unitInterval.symm_symm, hla, hqe1, key, neg_zero, h4]

/-- **The marking of a model.**  An orientation-preserving diffeomorphism onto the surface of a
setting under which the loops across the holes die below and those round them above takes the
standard letters, along a path, to the letters of a sphere marking. -/
theorem exists_modelMarking_of_dies
    (Ψ : HandlebodyProfile.Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ s.surface.carrier)
    (hΨ : IsOrientationPreserving (StandardCollar.orientation g) s.surface.orientation Ψ)
    (hb : ∀ k, k < g → FundamentalGroup.map ((⟨Set.inclusion inter_subset_left,
      continuous_inclusion inter_subset_left⟩ :
        C(↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ), ↥(closure (sphereSide s)))).comp
      ((levelHomeomorph s : C(s.surface.carrier, _)).comp ⟨Ψ, Ψ.continuous⟩)) (base g)
      ((loops g).s k) = 1)
    (ha : ∀ k, k < g → FundamentalGroup.map ((⟨Set.inclusion inter_subset_right,
      continuous_inclusion inter_subset_right⟩ :
        C(↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ), ↥((sphereSide s)ᶜ))).comp
      ((levelHomeomorph s : C(s.surface.carrier, _)).comp ⟨Ψ, Ψ.continuous⟩)) (base g)
      ((loops g).x k) = 1) :
    ∃ (m : HeegaardMarking orientedSphereThree.orientation g (closure (sphereSide s))
        (sphereSide s)ᶜ)
      (p : Path (levelHomeomorph s (Ψ (base g))) m.base), IsSphereMarking s m ∧
      ∀ x, FreeGroup.lift (Sum.elim m.a m.b) x = FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.map ((levelHomeomorph s :
          C(s.surface.carrier, ↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ))).comp
            ⟨Ψ, Ψ.continuous⟩) (base g) (FreeGroup.lift (modelLetters g (loops g)) x)) := by
  set E : C(HandlebodyProfile.Surface g, ↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ)) :=
    (levelHomeomorph s : C(s.surface.carrier, _)).comp ⟨Ψ, Ψ.continuous⟩
  let e : HandlebodyProfile.Surface g ≃ₜ ↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ) :=
    Ψ.toHomeomorph.trans (levelHomeomorph s)
  have hbij : ∀ y, Bijective (FundamentalGroup.map E y) := fun y =>
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv).fullyFaithfulFunctor
      |>.map_bijective _ _
  have hgen := isStandardSurfaceGenerators_modelLetters (isStandardSurfaceGenerators_loops g)
  rcases g.eq_zero_or_pos with hg | hg
  · obtain ⟨m, hm, q, hq⟩ := exists_isSphereMarking_of_generators s
      (hgen.map (hbij (base g))) (fun i => absurd i.2 (by omega)) (fun i => absurd i.2 (by omega))
      fun i => absurd i.2 (by omega)
    refine ⟨m, q, hm, fun x => (hq x).trans (congrArg _ ?_)⟩
    exact DFunLike.congr_fun (FreeGroup.ext_hom _
      ((FundamentalGroup.map E (base g)).comp (FreeGroup.lift (modelLetters g (loops g))))
      fun l => by rcases l with i | i <;> exact absurd i.2 (by omega)) x
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨γ, η, -, h0, -, hmeet, ⟨u₀, t₀, hγ, hη⟩, c, la, lb, hla, hlb, -, hs, hx⟩ :=
    exists_handleCurves n.lt_succ_self
  set P := loops (n + 1)
  set C : FundamentalGroup (HandlebodyProfile.Surface (n + 1)) (base (n + 1)) :=
    (prefixProd P.y n * P.s n)⁻¹
  obtain ⟨w, hw⟩ := exists_loop C
  set T : FundamentalGroup (HandlebodyProfile.Surface (n + 1)) (base (n + 1)) ≃*
      FundamentalGroup _ (γ 0) := FundamentalGroup.fundamentalGroupMulEquivOfPath c
  set F : FundamentalGroup (HandlebodyProfile.Surface (n + 1)) (base (n + 1)) →*
      FundamentalGroup ↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ) (E (γ 0)) :=
    (FundamentalGroup.map E (γ 0)).comp
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (w.trans c)).toMonoidHom
  have hF : ∀ z, F z = FundamentalGroup.map E (γ 0) (T (C * z * C⁻¹)) := fun z => by
    show FundamentalGroup.map E (γ 0)
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (w.trans c) z) = _
    rw [equivOfPath_trans, equivOfPath_loop, hw]
  have hbF : Bijective F := (hbij _).comp (MulEquiv.bijective _)
  have hTconj : ∀ {z} (c' : Path (base (n + 1)) z) (l : Path z z),
      T (FundamentalGroup.fromPath (mk ((c'.trans l).trans c'.symm))) =
        FundamentalGroup.fromPath (mk (((c.symm.trans c').trans l).trans
          (c.symm.trans c').symm)) := fun c' l => by
    show mk (c.symm.trans (((c'.trans l).trans c'.symm).trans c)) = _
    simp [FundamentalGroup.fromPath, Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]
  set iU := FundamentalGroup.map (⟨Set.inclusion inter_subset_left,
    continuous_inclusion inter_subset_left⟩ :
      C(↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ), ↥(closure (sphereSide s)))) (E (γ 0))
  set iV := FundamentalGroup.map (⟨Set.inclusion inter_subset_right,
    continuous_inclusion inter_subset_right⟩ :
      C(↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ), ↥((sphereSide s)ᶜ))) (E (γ 0))
  -- the loops across the holes die below and those about them above
  have hkill : ∀ k, k < n + 1 → iU (F (P.s k)) = 1 ∧ iV (F (P.y k)) = 1 := fun k hk => by
    have hT : ∀ {Y : Type} [TopologicalSpace Y] (j : C(HandlebodyProfile.Surface (n + 1), Y))
        {z : FundamentalGroup (HandlebodyProfile.Surface (n + 1)) (base (n + 1))},
        FundamentalGroup.map j _ z = 1 → FundamentalGroup.map j (γ 0) (T z) = 1 := fun j z hz => by
      rw [map_equivOfPath, hz, map_one]
    have hsk : iU (FundamentalGroup.map E (γ 0) (T (P.s k))) = 1 :=
      (fundamentalGroup_map_comp _ E _).symm.trans (hT _ (hb k hk))
    have hxk : iV (FundamentalGroup.map E (γ 0) (T (P.x k))) = 1 :=
      (fundamentalGroup_map_comp _ E _).symm.trans (hT _ (ha k hk))
    constructor
    · simp only [hF, map_mul, map_inv, hsk, mul_one, mul_inv_cancel]
    · simp only [Tuple.y, hF, map_mul, map_inv, hxk, mul_one, mul_inv_cancel]
  set la' := la.map E.continuous
  set lb' := lb.map E.continuous
  have hcl : ∀ l : Path (γ 0) (γ 0),
      FundamentalGroup.map E (γ 0)
          (T (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm)))) =
        FundamentalGroup.fromPath (mk (l.map E.continuous)) := fun l => by
    rw [hTconj, show mk (((c.symm.trans c).trans l).trans (c.symm.trans c).symm) = mk l by
      simp [Path.trans_symm]]
    rfl
  have ha0 : F (modelLetters (n + 1) P (Sum.inl 0)) =
      FundamentalGroup.fromPath (mk lb'.symm) := by
    have : C * modelLetters (n + 1) P (Sum.inl 0) * C⁻¹ = ((P.x n)⁻¹)⁻¹ := by
      simp only [C, modelLetters_inl, Fin.rev_zero, Fin.val_last, Tuple.y]
      group
    rw [hF, this, map_inv, map_inv, ← hx, hcl]
    rfl
  have hb0 : F (modelLetters (n + 1) P (Sum.inr 0)) =
      FundamentalGroup.fromPath (mk la'.symm) := by
    have : C * modelLetters (n + 1) P (Sum.inr 0) * C⁻¹ = (P.s n)⁻¹ := by
      simp only [C, modelLetters_inr, Fin.rev_zero, Fin.val_last]
      group
    rw [hF, this, map_inv, map_inv, ← hs, hcl]
    rfl
  have hrange : range lb' ∩ range la' = {E (γ 0)} := by
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, lb'.source⟩, 0, la'.source⟩)
    rintro _ ⟨⟨u, hu⟩, t, rfl⟩
    have ht : γ (t : ℝ) = η (u : ℝ) := by rw [← hla, ← hlb]; exact (e.injective hu).symm
    obtain ⟨m, hm⟩ := hmeet t u ht
    have hper := γ.periodic.int_mul m 0
    simp only [zero_add, mul_one] at hper
    show E (la t) = E (γ 0)
    rw [hla, hm, hper]
  obtain ⟨m, hm, q, hq⟩ := exists_isSphereMarking_of_generators s (hgen.map hbF)
    (fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact ⟨lb'.symm, la'.symm, ha0.symm, hb0.symm, (injOn_map_loop e hlb).2,
        (injOn_map_loop e hla).2, by rw [Path.symm_range, Path.symm_range]; exact hrange,
        crossesPositively_modelLoops s hΨ n.lt_succ_self hγ hη h0 e (fun _ => rfl) hla hlb⟩)
    (fun i => by
      show iV (F _) = 1
      simp only [Function.comp_apply, modelLetters_inl, map_mul, map_inv,
        (hkill _ (i.rev).isLt).2, mul_one, mul_inv_cancel])
    (fun i => by
      show iU (F _) = 1
      simp only [Function.comp_apply, modelLetters_inr, map_mul, map_inv,
        (hkill _ (i.rev).isLt).1, inv_one, mul_one, mul_inv_cancel])
  refine ⟨m, ((w.trans c).map E.continuous).trans q, hm, fun x => ?_⟩
  refine (hq x).trans ((congrArg _ ?_).trans
    (equivOfPath_trans ((w.trans c).map E.continuous) q _).symm)
  refine Eq.trans ?_ (map_equivOfPath E (w.trans c) _)
  exact DFunLike.congr_fun (FreeGroup.ext_hom _
    (F.comp (FreeGroup.lift (modelLetters (n + 1) P))) fun l => by rcases l with i | i <;> simp) x

/-- A model that carries curves of the classes of the loops across the holes to the lower system
and circles round the holes to the upper one has such a marking. -/
theorem exists_modelMarking
    (Ψ : HandlebodyProfile.Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ s.surface.carrier)
    (hΨ : IsOrientationPreserving (StandardCollar.orientation g) s.surface.orientation Ψ)
    {c : Fin g → SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g)}
    (hc : ∀ k : Fin g, LoopRepresents (c k).toFun ((loops g).s k))
    (hlow : ∀ k : Fin g, Ψ '' (c k).range = (s.low.curve k).range)
    (hhigh : ∀ k : Fin g, Ψ '' {p | 0 < incl p 2 ∧ sqDist k ((k : ℕ) + 1) (plane p) =
      innerRadius k ((k : ℕ) + 1) ^ 2} = (s.high.curve k).range) :
    ∃ (m : HeegaardMarking orientedSphereThree.orientation g (closure (sphereSide s))
        (sphereSide s)ᶜ)
      (p : Path (levelHomeomorph s (Ψ (base g))) m.base), IsSphereMarking s m ∧
      ∀ x, FreeGroup.lift (Sum.elim m.a m.b) x = FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.map ((levelHomeomorph s :
          C(s.surface.carrier, ↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ))).comp
            ⟨Ψ, Ψ.continuous⟩) (base g) (FreeGroup.lift (modelLetters g (loops g)) x)) := by
  refine exists_modelMarking_of_dies s Ψ hΨ (fun k hk => ?_) fun k hk => ?_
  · obtain ⟨D, hD, hDs, hDt⟩ := exists_lowDisc s (hlow ⟨k, hk⟩)
    obtain ⟨ℓ, q, hℓ, hs⟩ := hc ⟨k, hk⟩
    rw [show (loops g).s k = _ from hs]
    refine map_conj_eq_one _ _ (fromPath_eq_one_of_disc _ hD hDs (a := 0) fun r => ?_)
    rw [hDt, add_zero]
    show (levelHomeomorph s (Ψ (ℓ r)) : SphereThree) = _
    rw [hℓ]
  · obtain ⟨γ, η, -, -, -, -, ⟨u, -, -, hη⟩, c, -, lb, -, hlb, -, -, hx⟩ := exists_handleCurves hk
    obtain ⟨D, hD, hDs, hDt⟩ := exists_highDisc s hhigh hk
    refine inv_inj.1 ?_
    rw [inv_one, ← map_inv, ← hx]
    refine map_conj_eq_one _ _ (fromPath_eq_one_of_disc _ hD hDs (a := u) fun r => ?_)
    rw [hDt]
    show (levelHomeomorph s (Ψ (lb r)) : SphereThree) = _
    rw [hlb, hη]

/-- Every setting has a sphere marking. -/
theorem exists_isSphereMarking :
    ∃ m : HeegaardMarking orientedSphereThree.orientation g (closure (sphereSide s))
      (sphereSide s)ᶜ,
      IsSphereMarking s m := by
  obtain ⟨Ψ, -, -, hΨ, -, -, hlow, hhigh⟩ := exists_systemModel s
  obtain ⟨m, -, hm, -⟩ := exists_modelMarking s Ψ hΨ
    (c := fun k => arcCurve g true k.isLt)
    (fun k => by
      rw [show (loops g).s k = crossing g (true, false) (true, true) k from switch_inv _ _]
      exact loopRepresents_arcCurve k.isLt true)
    hlow hhigh
  exact ⟨m, hm⟩

end ConjectureProofs.Semiclassical

end
