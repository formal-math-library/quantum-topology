/-
Topological pants decompositions by smooth curves as maximal simple diagrams.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.PantsFamily
import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Surgery
import Canon.Lemmas.Knot.CurveLoop
import Canon.Knot.Basic

/-!
# A pants decomposition by smooth curves as a maximal simple diagram

Disjoint smooth curves that bound no disc and are ambient isotopic cobound an annulus: freely
homotopic families are carried onto each other by one isotopy, and so is a thin annulus beside the
first curve.  So a family of smooth curves that is maximal among essential curves up to isotopy is
maximal among curves up to annuli.

## Main results

* `Export.coboundAnnulus_of_ambientIsotopic`
* `Export.isPantsDecomposition_linkDiagram`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Export

open Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- Disjoint smooth curves that are ambient isotopic, the first bounding no disc, cobound an
annulus. -/
theorem coboundAnnulus_of_ambientIsotopic (o : ManifoldOrientation (𝓡 2) F)
    {γ δ : SimpleClosedCurve (𝓡 2) F} (hd : Disjoint γ.range δ.range) (hγ : ¬ γ.BoundsDisc)
    (h : Knot.AmbientIsotopic γ.range δ.range) : γ.CoboundAnnulus δ := by
  obtain ⟨G, hG, h0, him⟩ := h
  have hc := γ.contMDiff_toFun.continuous
  have hmid : _root_.Surface.LoopHomotopic γ.toFun fun t => G 1 (γ t) :=
    ⟨fun p => G (projIcc (0 : ℝ) 1 zero_le_one p.1) (γ p.2),
      hG.comp (f := fun p : ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one p.1, γ p.2))
        ((continuous_projIcc.comp continuous_fst).prodMk (hc.comp continuous_snd)),
      fun t => by
        show G (projIcc (0 : ℝ) 1 zero_le_one 0) (γ t) = γ t
        rw [projIcc_left]
        exact DFunLike.congr_fun h0 (γ t),
      fun t => by
        show G (projIcc (0 : ℝ) 1 zero_le_one 1) (γ t) = G 1 (γ t)
        rw [projIcc_right]
        rfl,
      fun u t => congrArg _ (γ.periodic t)⟩
  obtain ⟨ε, hε, h'⟩ := _root_.Surface.LoopHomotopic.of_range_subset_range
    (α := fun t => G 1 (γ t)) (β := δ.toFun) ((G 1).continuous.comp hc)
    (fun t => congrArg _ (γ.periodic t))
    (fun t t' e => γ.injective_mod t t' ((G 1).injective e)) δ.contMDiff_toFun.continuous
    δ.periodic δ.injective_mod
    (range_subset_iff.2 fun t => him.subset (mem_image_of_mem _ ⟨t, rfl⟩))
  -- a parallel copy of the first curve
  obtain ⟨e, he, hcore, -⟩ := γ.exists_band_subset o isOpen_univ (subset_univ _)
  have h0r : (he.parallel 0).range = γ.range := congrArg Set.range (funext hcore)
  have hpar : _root_.Surface.LoopHomotopic (he.parallel 1).toFun γ.toFun :=
    ⟨fun p => e (p.2, 1 - p.1), he.contMDiff.continuous.comp (by fun_prop),
      fun t => by show e (t, 1 - 0) = e (t, 1); rw [sub_zero],
      fun t => by show e (t, 1 - 1) = γ t; rw [sub_self]; exact hcore t,
      fun u t => he.periodic t _⟩
  have hnull : ∀ z, ¬ _root_.Surface.LoopHomotopic γ.toFun fun _ => z :=
    fun z => γ.not_loopHomotopic_const_of_not_boundsDisk o hγ z
  have hdx : Pairwise fun i j => Disjoint (![γ, he.parallel 1] i).range
      (![γ, he.parallel 1] j).range := fun i j hij => by
    have h01 : Disjoint γ.range (he.parallel 1).range := h0r ▸ he.disjoint_parallel zero_ne_one
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact h01
      | exact h01.symm
  have hdy : Pairwise fun i j => Disjoint (![γ, δ] i).range (![γ, δ] j).range := fun i j hij => by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hd
      | exact hd.symm
  obtain ⟨φ, hφ, hun⟩ := exists_isCompactlyIsotopicToId_image_iUnion_eq_of_not_loopHomotopic
    (x := ![γ, he.parallel 1]) (y := ![γ, δ]) o hdx
    (Fin.forall_fin_two.2 ⟨hnull, fun z hz => hnull z (hpar.symm.trans hz)⟩) hdy
    (Fin.forall_fin_two.2 ⟨⟨1, .inl rfl, by
      simpa using _root_.Surface.LoopHomotopic.refl hc γ.periodic⟩,
      ⟨ε, hε, hpar.trans (hmid.trans h')⟩⟩)
  obtain ⟨Φ, -, -, -, rfl, -⟩ := hφ
  -- the annulus beside the first curve, moved
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  let f : Circle × unitInterval → F := fun p => Φ 1 (b (p.1, (p.2 : ℝ)))
  have hf : IsEmbedding f := (Φ 1).toHomeomorph.isEmbedding.comp (hb.isEmbedding.comp
    ((IsEmbedding.id).prodMap IsEmbedding.subtypeVal))
  have hlev : ∀ s : unitInterval, f '' {p | p.2 = s} = Φ 1 '' (he.parallel s).range := fun s => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, t⟩, rfl : t = s, rfl⟩
      refine ⟨_, ⟨Complex.arg (u : ℂ) / (2 * Real.pi), rfl⟩, ?_⟩
      show Φ 1 (e (_, (t : ℝ))) = Φ 1 (b (u, (t : ℝ)))
      rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨(Circle.exp (2 * Real.pi * x), s), rfl, congrArg (Φ 1) (hbe x s)⟩
  have hu : Φ 1 '' γ.range ∪ Φ 1 '' (he.parallel 1).range = γ.range ∪ δ.range := by
    rw [← image_union]
    have e₁ : ∀ a b : SimpleClosedCurve (𝓡 2) F, (⋃ i, (![a, b] i).range) = a.range ∪ b.range :=
      fun a b => by
        ext
        simp [Fin.exists_fin_two]
    simpa only [e₁] using hun
  have hside : ∀ x : SimpleClosedCurve (𝓡 2) F, Φ 1 '' x.range ⊆ γ.range ∪ δ.range →
      Φ 1 '' x.range ⊆ γ.range ∨ Φ 1 '' x.range ⊆ δ.range := fun x hx =>
    isPreconnected_iff_subset_of_fully_disjoint_closed
      (x.isCompact_range.image (Φ 1).continuous).isClosed |>.1
      ((isPreconnected_range x.contMDiff_toFun.continuous).image _ (Φ 1).continuous.continuousOn)
      _ _ γ.isCompact_range.isClosed δ.isCompact_range.isClosed hx hd
  have hne : ∀ x : SimpleClosedCurve (𝓡 2) F, x.range.Nonempty := fun x => ⟨x 0, 0, rfl⟩
  have hdΦ : Disjoint (Φ 1 '' γ.range) (Φ 1 '' (he.parallel 1).range) :=
    disjoint_image_of_injective (Φ 1).injective (h0r ▸ he.disjoint_parallel zero_ne_one)
  have hf0 : f '' {p | p.2 = 0} = Φ 1 '' γ.range := by rw [hlev, Set.Icc.coe_zero, h0r]
  have hf1 : f '' {p | p.2 = 1} = Φ 1 '' (he.parallel 1).range := by rw [hlev, Set.Icc.coe_one]
  have split : ∀ {A B P Q : Set F}, A ∪ B = P ∪ Q → Disjoint P Q → A ⊆ P → B ⊆ Q →
      A = P ∧ B = Q := fun {A B P Q} hu hd hA hB => by
    refine ⟨hA.antisymm fun y hy => ?_, hB.antisymm fun y hy => ?_⟩
    · rcases hu.ge (Or.inl hy) with h | h
      · exact h
      · exact absurd (hB h) (disjoint_left.1 hd hy)
    · rcases hu.ge (Or.inr hy) with h | h
      · exact absurd (hA h) (disjoint_right.1 hd hy)
      · exact h
  have all : ∀ {P Q : Set F}, Φ 1 '' γ.range ⊆ P → Φ 1 '' (he.parallel 1).range ⊆ P →
      Disjoint P Q → Φ 1 '' γ.range ∪ Φ 1 '' (he.parallel 1).range = P ∪ Q → Q = ∅ :=
    fun {P Q} h1 h2 hd hu => disjoint_self.1 ((hd.mono_left ((union_subset h1 h2).trans'
      (subset_union_right.trans hu.ge))))
  rcases hside γ (hu ▸ subset_union_left) with h1 | h1 <;>
    rcases hside (he.parallel 1) (hu ▸ subset_union_right) with h2 | h2
  · exact absurd (all h1 h2 hd hu) (hne δ).ne_empty
  · obtain ⟨e1, e2⟩ := split hu hd h1 h2
    exact ⟨f, hf, hf0.trans e1, hf1.trans e2⟩
  · obtain ⟨e1, e2⟩ := split (hu.trans (union_comm _ _)) hd.symm h1 h2
    exact _root_.Surface.CoboundAnnulus.symm ⟨f, hf, hf0.trans e1, hf1.trans e2⟩
  · exact absurd (all h1 h2 hd.symm (hu.trans (union_comm _ _))) (hne γ).ne_empty

/-- A component of a link of a surface, run with period one. -/
def componentCurve {k : ℕ} (P : Knot.Link (𝓡 2) F k) (i : Fin k) : SimpleClosedCurve (𝓡 2) F where
  toFun t := P i (2 * Real.pi * t)
  contMDiff_toFun := (P.contMDiff i).comp (contDiff_const.mul contDiff_id).contMDiff
  periodic t := by
    show P i (2 * Real.pi * (t + 1)) = P i (2 * Real.pi * t)
    rw [mul_add, mul_one]
    exact P.periodic i _
  injective_mod a b h := by
    obtain ⟨-, n, hn⟩ := P.injective h
    refine ⟨-n, ?_⟩
    have := mul_left_cancel₀ Real.two_pi_pos.ne'
      (show 2 * Real.pi * (a - b) = 2 * Real.pi * n by linarith)
    push_cast
    linarith
  immersion t h := by
    refine P.mfderiv_ne_zero i (2 * Real.pi * t) (ContinuousLinearMap.ext_ring ?_)
    have e := curveVelocity_comp (I := 𝓡 2) (γ := P i) (h := fun s : ℝ => 2 * Real.pi * s) (t := t)
      ((P.contMDiff i).mdifferentiableAt (by simp)) (differentiableAt_id.const_mul _)
    rw [show deriv (fun s => 2 * Real.pi * s) t = 2 * Real.pi by simp] at e
    exact (smul_eq_zero.1 (e.symm.trans h)).resolve_left Real.two_pi_pos.ne'

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] in
/-- The velocity of a component run with period one. -/
theorem velocity_componentCurve {k : ℕ} (P : Knot.Link (𝓡 2) F k) (i : Fin k) (t : ℝ) :
    (componentCurve P i).velocity t =
      (2 * Real.pi) • (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P i) (2 * Real.pi * t) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) := by
  have e := curveVelocity_comp (I := 𝓡 2) (γ := P i) (h := fun s : ℝ => 2 * Real.pi * s) (t := t)
    ((P.contMDiff i).mdifferentiableAt (by simp)) (differentiableAt_id.const_mul _)
  rw [show deriv (fun s => 2 * Real.pi * s) t = 2 * Real.pi by simp] at e
  exact e

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] in
/-- Running with period one keeps the points of a component. -/
theorem range_componentCurve {k : ℕ} (P : Knot.Link (𝓡 2) F k) (i : Fin k) :
    (componentCurve P i).range = Set.range (P i) :=
  ((EquivLike.surjective (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne')).range_comp (P i) :)

/-- The diagram of a link whose components bound no discs. -/
def linkDiagram {k : ℕ} (P : Knot.Link (𝓡 2) F k) (h : ∀ i, ¬ (componentCurve P i).BoundsDisc) :
    SimpleDiagram (𝓡 2) F where
  numComponents := k
  component := componentCurve P
  disjoint i j hij := by
    refine disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact hij (P.injective hb).1.symm
  not_boundsDisc := h

omit [IsManifold (𝓡 2) ∞ F] [CompactSpace F] in
/-- A curve null-homotopic as a subset is freely homotopic to a constant. -/
theorem exists_loopHomotopic_const_of_isContractibleCurve (γ : SimpleClosedCurve (𝓡 2) F)
    (h : _root_.Surface.IsContractibleCurve γ.range) :
    ∃ z, _root_.Surface.LoopHomotopic γ.toFun fun _ => z := by
  obtain ⟨c, hc, hr, z, ⟨H⟩⟩ := h
  let α : ℝ → F := fun t => c (Circle.exp (2 * Real.pi * t))
  have hαp : Periodic α 1 := fun t => by simp [α, mul_add, Circle.exp_add, Circle.exp_two_pi]
  have hα : _root_.Surface.LoopHomotopic α fun _ => z :=
    ⟨fun p => H (projIcc (0 : ℝ) 1 zero_le_one p.1, Circle.exp (2 * Real.pi * p.2)),
      H.continuous.comp (by fun_prop), fun t => by simp [α],
      fun t => by simp, fun u t => congrArg H (Prod.ext rfl (by
        simp [mul_add, Circle.exp_add, Circle.exp_two_pi]))⟩
  obtain ⟨ε, hε, h'⟩ := _root_.Surface.LoopHomotopic.of_range_subset_range (α := γ.toFun) (β := α)
    γ.contMDiff_toFun.continuous γ.periodic γ.injective_mod (c.continuous.comp (by fun_prop)) hαp
    (fun s t e => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.injective e)
      refine ⟨-m, ?_⟩
      have := mul_left_cancel₀ Real.two_pi_pos.ne'
        (show 2 * Real.pi * (s - t) = 2 * Real.pi * m by linarith)
      push_cast
      linarith)
    (fun y hy => by
      obtain ⟨u, rfl⟩ := hr.ge hy
      exact ⟨Complex.arg (u : ℂ) / (2 * Real.pi), by
        show c (Circle.exp (2 * Real.pi * _)) = c u
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩)
  obtain ⟨K, hK, hK0, hK1, hKp⟩ := hα
  refine ⟨z, h'.trans ⟨fun p => K (p.1, ε * p.2), hK.comp (by fun_prop), fun t => hK0 _,
    fun t => hK1 _, fun u t => ?_⟩⟩
  rcases hε with rfl | rfl
  · simpa using hKp u t
  · have := hKp u (-1 * (t + 1))
    rw [show (-1 : ℝ) * (t + 1) + 1 = -1 * t by ring] at this
    exact this.symm

/-- **A topological pants decomposition by smooth curves is a maximal simple diagram.** -/
theorem isPantsDecomposition_linkDiagram (o : ManifoldOrientation (𝓡 2) F) {k : ℕ}
    (P : Knot.Link (𝓡 2) F k)
    (hP : _root_.Surface.IsPantsDecomposition (Set.range fun e => Set.range (P e))) :
    ∃ h : ∀ i, ¬ (componentCurve P i).BoundsDisc, (linkDiagram P h).IsPantsDecomposition := by
  obtain ⟨hmem, hpair⟩ := hP.2.prop
  have hne : ∀ i, ¬ (componentCurve P i).BoundsDisc := fun i hb => by
    refine (hmem _ ⟨i, rfl⟩).2 ?_
    show _root_.Surface.IsContractibleCurve (Set.range (P i))
    rw [← range_componentCurve P i]
    exact _root_.Surface.BoundsDisk.isContractibleCurve hb
  have hinj : Injective fun e => Set.range (P e) := fun a b h => by
    obtain ⟨t, ht⟩ := (show Set.range (P a) = Set.range (P b) from h).le ⟨0, rfl⟩
    exact (P.injective ht).1.symm
  refine ⟨hne, finrank_euclideanSpace_fin, fun i j hij h => ?_, fun γ hγ => ?_⟩
  · refine (hpair ⟨i, rfl⟩ ⟨j, rfl⟩ (hinj.ne hij)).2 ?_
    show Knot.AmbientIsotopic (Set.range (P (i : Fin k))) (Set.range (P (j : Fin k)))
    rw [← range_componentCurve P (i : Fin k), ← range_componentCurve P (j : Fin k)]
    exact (linkDiagram P hne).ambientIsotopic_of_coboundAnnulus o hij h
  by_contra hno
  rw [not_or, not_exists] at hno
  have hdj : ∀ i, Disjoint γ.range (componentCurve P i).range := fun i =>
    hγ.mono_right (subset_iUnion (fun j => ((linkDiagram P hne).component j).range) i)
  have hnc : ¬ _root_.Surface.IsContractibleCurve γ.range := fun h => by
    obtain ⟨z, hz⟩ := exists_loopHomotopic_const_of_isContractibleCurve γ h
    exact γ.not_loopHomotopic_const_of_not_boundsDisk o hno.1 z hz
  have hmax := hP.2.le_of_ge
    (y := insert γ.range (Set.range fun e => Set.range (P e))) ⟨?_, ?_⟩ (subset_insert _ _)
  · obtain ⟨i, hi⟩ := hmax (mem_insert _ _)
    have h0 := hdj i
    rw [range_componentCurve, show Set.range (P i) = γ.range from hi] at h0
    exact Set.Nonempty.ne_empty (s := γ.range) ⟨γ 0, 0, rfl⟩ (disjoint_self.1 h0)
  · rintro c (rfl | hc)
    · exact ⟨γ.isSimpleClosedCurve_range, hnc⟩
    · exact hmem c hc
  · have key : ∀ i, ¬ Knot.AmbientIsotopic γ.range (Set.range (P i)) := fun i h =>
      hno.2 i (coboundAnnulus_of_ambientIsotopic o (hdj i) hno.1 (range_componentCurve P i ▸ h))
    have hdj' : ∀ i, Disjoint γ.range (Set.range (P i)) := fun i =>
      range_componentCurve P i ▸ hdj i
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · obtain ⟨i, rfl⟩ := hb
      exact ⟨hdj' i, key i⟩
    · obtain ⟨i, rfl⟩ := ha
      exact ⟨(hdj' i).symm, fun h => key i h.symm⟩
    · exact hpair ha hb hab

end Export
