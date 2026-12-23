import Canon.Lemmas.DiscEmbedding.Grope.DualMeridians
import Canon.Lemmas.DiscEmbedding.Grope.DualToriCircles
import Canon.Lemmas.DiscEmbedding.Grope.Slide.Assembly
import Canon.Lemmas.DiscEmbedding.Grope.StageMeridian

/-!
# Negligible stages from negligible discs with dual tori

Negligible discs with dual tori become negligible stages.  First one null homotopy is chosen for a
line of one spare torus of each disc, off the discs.  Below all of these the tori for the pairs of
double points get distinct levels, they slide to parallels of the first sheets, and the tubes are
taken thin afterwards.  Each spare torus then still meets the stages at one point alone and its
line still dies in their complement, so the meridian of each stage dies there.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_tubedDiscs_isNegligible`: the stages.
-/

open Set Metric Function Filter Topology Complex
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- In a set containing a whole tube the lines along one period are null-homotopic at all offsets
and fibre coordinates, or at none. -/
theorem IsNullIn.translate {Λ : AddSubgroup ℂ} {R : ℂ × ℂ → M} (hR : IsTube J Λ R) {Y : Set M}
    (hY : ∀ p, R p ∈ Y) {c d w : ℂ} (h : IsNullIn Y R c d w) (hd : d ∈ Λ) (c' w' : ℂ) :
    IsNullIn Y R c' d w' := by
  refine h.of_homotopy (fun q => R (((1 - q.1 : ℝ) : ℂ) * c + (q.1 : ℂ) * c' + q.2 * d,
    ((1 - q.1 : ℝ) : ℂ) * w + (q.1 : ℂ) * w')) ?_ (fun t _ s => hY _) (fun t _ s => ?_)
    (fun s => by simp) fun s => by simp
  · exact (hR.contMDiff.continuous.comp (by fun_prop)).continuousOn
  · have := hR.apply_add hd (((1 - t : ℝ) : ℂ) * c + (t : ℂ) * c' + s * d)
      (((1 - t : ℝ) : ℂ) * w + (t : ℂ) * w')
    push_cast at this ⊢
    rw [← this]
    congr 2
    ring

/-- A null-homotopic line stays one after a map of `Y` into itself, also with either coordinate
conjugated. -/
theorem IsNullIn.comp_sheetFlip {R : ℂ × ℂ → M} {Y : Set M} {c d w : ℂ} {Φ : M → M}
    (hΦ : Continuous Φ) (hY : MapsTo Φ Y Y) (h : IsNullIn Y R c d w) (hd : d = 1 ∨ d = Complex.I)
    (sa sb : Bool) :
    IsNullIn Y (fun p => Φ (R (sheetFlip sa p.1, sheetFlip sb p.2))) (sheetFlip sa c) d
      (sheetFlip sb w) := by
  obtain ⟨γ, hγ, hnull⟩ := h
  let ΦY : C(Y, Y) := ⟨hY.restrict Φ Y Y, hΦ.restrict hY⟩
  have hline : ∃ e : C(Circle, Circle), ∀ s : ℝ, ∃ u : ℝ,
      e (Circle.exp (2 * Real.pi * s)) = Circle.exp (2 * Real.pi * u) ∧
        c + u * d = sheetFlip sa (sheetFlip sa c + s * d) := by
    cases sa with
    | true => exact ⟨ContinuousMap.id Circle, fun s => ⟨s, rfl, by simp [sheetFlip]⟩⟩
    | false =>
      obtain rfl | rfl := hd
      · exact ⟨ContinuousMap.id Circle, fun s => ⟨s, rfl, by simp [sheetFlip]⟩⟩
      · refine ⟨⟨fun z => z⁻¹, continuous_inv⟩, fun s => ⟨-s, ?_, by simp [sheetFlip]⟩⟩
        show (Circle.exp (2 * Real.pi * s))⁻¹ = _
        rw [← Circle.exp_neg, mul_neg]
  obtain ⟨e, he⟩ := hline
  refine ⟨ΦY.comp (γ.comp e), fun s => ?_, (hnull.comp_left e).comp_right ΦY⟩
  obtain ⟨u, hu, hcu⟩ := he s
  show Φ (γ (e (Circle.exp (2 * Real.pi * s))) : M) = _
  rw [hu, hγ, hcu]
  simp only [sheetFlip_sheetFlip]

namespace PlumbedDiscs

variable {ι : Type*} {D : PlumbedDiscs J M ι} {X : Set M}

/-- The solid tube of radius `ρ` and height `h` at a pair. -/
def solidTube (D : PlumbedDiscs J M ι) (pq : (ι × ℂ) × (ι × ℂ)) (h ρ : ℝ) : Set M :=
  (fun p : ℂ × ℝ => D.toFun pq.1.1 (pq.1.2 + p.1, (p.2 : ℂ))) '' (closedBall 0 ρ ×ˢ Icc 0 h)

/-- Thin solid tubes lie in every open set which contains their axes. -/
theorem eventually_solidTube_subset {pq : (ι × ℂ) × (ι × ℂ)} (hpq : pq ∈ D.pairs) {h : ℝ}
    (hh : h < D.radius) {O : Set M} (hO : IsOpen O)
    (haxis : ∀ t ∈ Icc (0 : ℝ) h, D.toFun pq.1.1 (pq.1.2, (t : ℂ)) ∈ O) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), D.solidTube pq h ρ ⊆ O := by
  have key : ∀ᶠ a in 𝓝 (0 : ℂ), ∀ t ∈ Icc (0 : ℝ) h,
      D.toFun pq.1.1 (pq.1.2 + a, (t : ℂ)) ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hmem : (pq.1.2 + (0 : ℂ), (t : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
      ⟨closedBall_subset_ball one_lt_two (add_mem_closedBall_fst hpq (by simpa using D.radius_pos)),
        mem_ball_zero_iff.2 (by rw [norm_real, Real.norm_of_nonneg ht.1]; exact ht.2.trans_lt hh)⟩
    have hc : ContinuousAt (fun q : ℂ × ℝ => D.toFun pq.1.1 (pq.1.2 + q.1, (q.2 : ℂ))) (0, t) :=
      ((D.contMDiffOn _).continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)).comp
          (f := fun q : ℂ × ℝ => (pq.1.2 + q.1, (q.2 : ℂ))) (by fun_prop)
    exact hc.eventually_mem (hO.mem_nhds (by simpa using haxis t ht))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 key
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)] with ρ hρ
  rintro _ ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
  exact hball (y := a) (by simpa using (mem_closedBall_zero_iff.1 ha).trans_lt hρ) t ht

variable [IsManifold J ∞ M]

/-- **Negligible stages.** Discs negligible off `X`, with dual tori, become tubed discs whose
stages are negligible off `X` and avoid any given compact set off `X` and the discs; the lines of
their tori are null-homotopic off `X`. -/
theorem exists_tubedDiscs_isNegligible [CompleteSpace EM] [T2Space M]
    [LocallyPathConnectedSpace M] [Finite ι] (hXc : IsClosed X) (hX : D.AttachedTo X)
    (DT : DualTori J X D) (hD : IsNegligible (J.interior M \ X) D.support) {K : Set M}
    (hK : IsCompact K) (hKY : K ⊆ (J.interior M \ X) \ D.support) :
    ∃ T : TubedDiscs J M ι, T.toPlumbedDiscs = D ∧
      (∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X ∧
        (∀ p, T.torus pq p ∈ J.interior M \ X) ∧ ∀ c w : ℂ,
          IsNullIn (J.interior M \ X) (T.torus pq) c 1 w ∧
            IsNullIn (J.interior M \ X) (T.torus pq) c Complex.I w) ∧
      Disjoint (⋃ i, T.stage i) K ∧
      IsNegligible (J.interior M \ X) (⋃ i, T.stage i) := by
  classical
  cases nonempty_fintype ι
  let Y := J.interior M \ X
  have hY : IsOpen Y := (J.isOpen_interior (n := ∞) (by simp)).sdiff hXc
  have hone : (1 : ℂ) ∈ gaussLattice := AddSubgroup.subset_closure (by simp)
  have hI : Complex.I ∈ gaussLattice := AddSubgroup.subset_closure (by simp)
  have hDTY : ∀ i p, DT.torus i p ∈ Y := fun i p =>
    ⟨(DT.isTube i).mem_interior p, DT.notMem i p⟩
  -- one point of each disc and one null homotopy of a line of its spare torus
  choose t x ht hx1 hxt hsingle using fun i => DT.exists_level hX i
  set c₀ : ℂ := -(1 + Complex.I) / 2 with hc₀
  have hKv : ∀ i, ∃ Kv : Set M, IsCompact Kv ∧ Kv ⊆ Y \ D.support ∧
      ∃ γ : C(Circle, Kv), γ.Nullhomotopic ∧ ∀ s : ℝ,
        (γ (Circle.exp (2 * Real.pi * s)) : M) = DT.torus i (c₀ + s * Complex.I, t i) := by
    intro i
    obtain ⟨β, hβ, hnull⟩ := (DT.null_snd i).translate (DT.isTube i) (hDTY i) hI c₀ (t i)
    have hmem : ∀ z, (β z : M) ∈ Y \ D.support := fun z => ⟨(β z).2, fun h => by
      obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
      rw [hβ] at h
      exact TubedDiscs.secondLine_notMem_gaussLattice s (DT.mem_support i _ _ (by simpa using (ht i).le) h)⟩
    let β' : C(Circle, ↥(Y \ D.support)) := ⟨fun z => ⟨β z, hmem z⟩, by fun_prop⟩
    obtain ⟨y, ⟨H⟩⟩ := hD β' (by exact hnull)
    refine ⟨range fun q => ((H q : ↥(Y \ D.support)) : M), isCompact_range (by fun_prop), ?_,
      ⟨fun z => ⟨β z, ((0 : I), z), by simp [β']⟩, by fun_prop⟩, ?_, fun s => hβ s⟩
    · rintro _ ⟨q, rfl⟩
      exact (H q).2
    · exact ⟨⟨y, ((1 : I), (1 : Circle)), by simp⟩,
        ⟨{ toFun := fun q => ⟨(H q : M), q, rfl⟩
           continuous_toFun := by fun_prop
           map_zero_left := fun z => Subtype.ext (by simp [β'])
           map_one_left := fun z => Subtype.ext (by simp) }⟩⟩
  choose Kv hKvc hKvY γv hγvnull hγv using hKv
  set K' : Set M := K ∪ ⋃ i, Kv i
  have hK'c : IsCompact K' := hK.union (isCompact_iUnion hKvc)
  have hK'Y : K' ⊆ Y \ D.support := union_subset hKY (iUnion_subset hKvY)
  -- distinct levels below all of these
  obtain ⟨N, hN⟩ := DT.thin K' (fun y hy => (hK'Y hy).1) hK'c
  set L : ℝ := min (min N 0) (-(∑ i, |t i|)) - 1
  have hLN : L + 1 ≤ N := by simp [L]
  have hL0 : L + 1 ≤ 0 := by simp [L]
  have hLt : ∀ i, L + 1 ≤ t i := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |t i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 : min (min N 0) (-(∑ i, |t i|)) ≤ -(∑ i, |t i|) := min_le_right _ _
    simp only [L]
    linarith [neg_abs_le (t i)]
  set e := D.pairs.equivFin
  set lev : (ι × ℂ) × (ι × ℂ) → ℝ := fun pq =>
    if h : pq ∈ D.pairs then L - (e ⟨pq, h⟩ : ℕ) else L
  have hlevle : ∀ pq, lev pq ≤ L := fun pq => by
    simp only [lev]
    split_ifs <;> simp
  have hlevinj : ∀ pq ∈ D.pairs, ∀ pq' ∈ D.pairs, pq ≠ pq' → lev pq ≠ lev pq' := by
    intro pq h pq' h' hne he
    simp only [lev, dif_pos h, dif_pos h', sub_right_inj, Nat.cast_inj] at he
    exact hne (congrArg Subtype.val (e.injective (Fin.ext he)))
  set R : (ι × ℂ) × (ι × ℂ) → ℂ × ℂ → M := fun pq p =>
    DT.torus pq.2.1 (p.1, OpenPartialHomeomorph.univBall (lev pq : ℂ) (1 / 4) p.2)
  have hlow : ∀ pq (w : ℂ),
      (OpenPartialHomeomorph.univBall (lev pq : ℂ) (1 / 4) w).re < L + 1 / 2 := fun pq w => by
    have h := univBall_mem_ball (lev pq : ℂ) (r := 1 / 4) (by norm_num) w
    rw [mem_ball, dist_eq_norm] at h
    have h' := (Complex.abs_re_le_norm _).trans_lt h
    rw [abs_lt, sub_re, ofReal_re] at h'
    linarith [hlevle pq]
  have hR : ∀ pq ∈ D.pairs, IsTube J gaussLattice (R pq) := fun pq _ =>
    (DT.isTube _).squeeze _ (by norm_num)
  have hR0 : ∀ pq z, R pq (z, 0) = DT.torus pq.2.1 (z, (lev pq : ℂ)) := fun pq z => by
    simp [R, OpenPartialHomeomorph.univBall_apply_zero]
  have hne0 : ∀ pq i (z z' : ℂ) (w : ℂ), w.re ≤ 0 → L + 1 / 2 ≤ w.re →
      R pq (z, 0) ≠ DT.torus i (z', w) := fun pq i z z' w hw hw' he => by
    rw [hR0] at he
    have := DT.level i pq.2.1 z' z w (lev pq : ℂ) hw he.symm
    rw [ofReal_re] at this
    linarith [hlevle pq]
  have hdisj : ∀ pq ∈ D.pairs, ∀ pq' ∈ D.pairs, pq ≠ pq' → ∀ z z', R pq (z, 0) ≠ R pq' (z', 0) := by
    intro pq h pq' h' hne z z' he
    rw [hR0, hR0] at he
    refine hlevinj pq h pq' h' hne ?_
    simpa using DT.level pq.2.1 pq'.2.1 z z' _ _
      (by rw [ofReal_re]; linarith [hlevle pq]) he
  -- where the tori may slide, and how high the parallels may be
  set U : Set M := Y \ K'
  have hU : IsOpen U := hY.sdiff hK'c.isClosed
  have hDU : ∀ i, ∀ y ∈ ball (0 : ℂ) 1, D.toFun i (y, 0) ∈ U := fun i y hy =>
    ⟨⟨D.mem_interior i _ ⟨ball_subset_ball one_le_two hy, mem_ball_self D.radius_pos⟩,
      fun h => (mem_ball_zero_iff.1 hy).ne
        ((hX i y (ball_subset_closedBall hy)).1 h)⟩,
      fun h => (hK'Y h).2 (mem_iUnion.2 ⟨i, y, ball_subset_closedBall hy, rfl⟩)⟩
  set y₀ : ι → M := fun i => DT.torus i (0, t i)
  obtain ⟨η, hη, hηy⟩ : ∃ η > (0 : ℝ), ∀ pq ∈ D.pairs, ∀ i, ∀ s ∈ Icc (0 : ℝ) η,
      s < D.radius → D.toFun pq.1.1 (pq.1.2, (s : ℂ)) ≠ y₀ i := by
    have hev : ∀ᶠ s : ℝ in 𝓝 0, ∀ pq ∈ D.pairs, ∀ i,
        D.toFun pq.1.1 (pq.1.2, (s : ℂ)) ≠ y₀ i := by
      refine (eventually_all_finset D.pairs).2 fun pq hpq => eventually_all.2 fun i => ?_
      have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
      have hc : ContinuousAt (fun s : ℝ => D.toFun pq.1.1 (pq.1.2, (s : ℂ))) 0 :=
        ((D.contMDiffOn _).continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
          ⟨closedBall_subset_ball one_lt_two
            (by simpa using add_mem_closedBall_fst hpq h0 : pq.1.2 ∈ closedBall (0 : ℂ) 1),
            by simpa using D.radius_pos⟩)).comp (f := fun s : ℝ => (pq.1.2, (s : ℂ))) (by fun_prop)
      refine hc.eventually_ne ?_
      simp only [ofReal_zero]
      intro he
      obtain ⟨hij, hxy, -⟩ | ⟨pq', hpq', ⟨hi, -, hxp, -⟩ | ⟨hi, -, -, hxp⟩⟩ :=
        D.eq_cases (mem_closedBall_zero_iff.2 (hx1 i).le)
          (by simpa using add_mem_closedBall_fst hpq h0) h0 h0 ((hxt i).trans he.symm)
      · exact (hsingle i pq hpq).1 (Prod.ext hij hxy)
      · exact (hsingle i pq' hpq').1 (Prod.ext hi.symm (by simpa [sheetFlip_zero] using hxp))
      · exact (hsingle i pq' hpq').2 (Prod.ext hi.symm (by simpa [sheetFlip_zero] using hxp))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨η / 2, half_pos hη, fun pq hpq i s hs _ => hball ?_ pq hpq i⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2]
  obtain ⟨h, Φ, sg, hh, hhη, ⟨C, hC, hCU, hCid⟩, hd, hP₀, ρ₀, hρ₀, hT⟩ :=
    exists_tubedDiscs (R := R) hR
      (fun pq _ w => DT.mem_disc _ _ (by linarith [hlow pq w]))
      (fun pq _ z w hz => DT.mem_support _ _ _ (by linarith [hlow pq w]) hz)
      (fun pq _ ⟨z, hz, he⟩ => DT.notMem _ _
        (show R pq 0 ∈ X from he ▸ (hX _ z (sphere_subset_closedBall hz)).2
          (mem_sphere_zero_iff_norm.1 hz)))
      hdisj hU hDU (P₀ := range y₀) (finite_range _)
      (fun pq _ ⟨i, hi⟩ => hne0 pq i 0 0 (t i) (by simpa using (ht i).le)
        (by rw [ofReal_re]; linarith [hLt i]) hi.symm)
      (lt_min hη D.radius_pos)
  rw [lt_min_iff] at hhη
  have hΦY : MapsTo Φ Y Y := fun y hy => by
    by_cases hyC : Φ y ∈ C
    · exact (hCU hyC).1.1
    · rwa [show Φ y = y from Φ.injective (hCid _ hyC)]
  have hΦK : ∀ y ∈ K', Φ y = y := fun y hy => hCid y fun hc => (hCU hc).1.2 hy
  have hΦsupp : ∀ y, Φ y ∈ D.support ↔ y ∈ D.support := fun y => by
    simp only [support, mem_iUnion, hd]
  -- thin tubes
  have hsquare : IsCompact ((fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  set slice : ι → Set M := fun i => range fun z => Φ (DT.torus i (z, t i))
  have hslicec : ∀ i, IsCompact (slice i) := fun i => by
    have hc : Continuous fun z => Φ (DT.torus i (z, t i)) :=
      Φ.continuous.comp ((DT.isTube i).contMDiff.continuous.comp (by fun_prop))
    convert hsquare.image hc using 1
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨z, rfl⟩
    refine ⟨_, mem_image_of_mem _ (show (Int.fract z.re, Int.fract z.im) ∈
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        Int.fract_nonneg _, (Int.fract_lt_one _).le⟩), ?_⟩
    refine congrArg Φ (((DT.isTube i).eq_iff _ _).2 ⟨rfl, ?_⟩)
    exact mem_gaussLattice.2 ⟨⟨⌊z.re⌋, by simp⟩, ⌊z.im⌋, by simp⟩
  set O : Set M := Y \ (K' ∪ ⋃ i, slice i)
  have hO : IsOpen O := hY.sdiff (hK'c.union (isCompact_iUnion hslicec)).isClosed
  have haxis : ∀ pq ∈ D.pairs, ∀ s ∈ Icc (0 : ℝ) h, D.toFun pq.1.1 (pq.1.2, (s : ℂ)) ∈ O := by
    intro pq hpq s hs
    have hsn : ‖(s : ℂ)‖ < D.radius := by
      rw [norm_real, Real.norm_of_nonneg hs.1]
      exact hs.2.trans_lt hhη.2
    have hp := D.plumbed pq hpq 0 s (by simpa using D.radius_pos) hsn
    rw [add_zero, sheetFlip_zero] at hp
    have hz := add_mem_closedBall_snd hpq (a := sheetFlip (D.sign pq) (s : ℂ))
      (by rw [norm_sheetFlip]; exact hsn)
    have hz1 : ‖pq.2.2 + sheetFlip (D.sign pq) (s : ℂ)‖ < 1 := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_sheetFlip]
      linarith [(D.norm_pairs pq hpq).2]
    have hsupp : D.toFun pq.1.1 (pq.1.2, (s : ℂ)) ∈ D.support :=
      hp ▸ mem_iUnion.2 ⟨pq.2.1, _, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hp]
      exact (hDU pq.2.1 _ (mem_ball_zero_iff.2 hz1)).1
    rintro (hk | hsl)
    · exact (hK'Y hk).2 hsupp
    obtain ⟨i, z, he⟩ := mem_iUnion.1 hsl
    dsimp only at he
    have hzl := DT.mem_support i z (t i) (by simpa using (ht i).le)
      ((hΦsupp _).1 (he ▸ hsupp))
    have := (DT.isTube i).apply_add hzl 0 (t i)
    rw [zero_add] at this
    rw [this, hP₀ _ ⟨i, rfl⟩] at he
    exact hηy pq hpq i s ⟨hs.1, hs.2.trans hhη.1.le⟩ (hs.2.trans_lt hhη.2) he.symm
  obtain ⟨ρ, hsolid, hρρ₀, hρr, hρ : (0 : ℝ) < ρ⟩ := (((eventually_all_finset D.pairs).2
    fun pq hpq => eventually_solidTube_subset hpq hhη.2 hO (haxis pq hpq)).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hρ₀)).and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds D.radius_pos)).and
          self_mem_nhdsWithin))).exists
  obtain ⟨T, rfl, hTh, hTρ, htorus⟩ := hT ρ hρ hρρ₀
  have htubeB : ∀ pq ∈ T.pairs, T.tube pq ⊆ T.solidTube pq h ρ := fun pq _ => by
    rw [TubedDiscs.tube, solidTube, hTρ, hTh]
    exact image_mono (prod_mono_left sphere_subset_closedBall)
  have hpunct : ∀ pq z, T.torus pq (z, 0) = Φ (R pq (sheetFlip (sg pq).1 z, 0)) := fun pq z => by
    rw [htorus, sheetFlip_zero]
  have htorusY : ∀ pq p, T.torus pq p ∈ Y := fun pq p => by
    rw [htorus]
    exact hΦY (hDTY _ _)
  have hK'stage : ∀ y ∈ K', y ∉ ⋃ j, T.stage j := fun y hy hys => by
    obtain ⟨j, x, hx, he⟩ | ⟨pq, hpq, hyt | ⟨z, -, he⟩⟩ := T.mem_iUnion_stage_iff.1 hys
    · exact (hK'Y hy).2 (mem_iUnion.2 ⟨j, x, T.kept_subset_closedBall j hx, he⟩)
    · exact (hsolid pq hpq (htubeB pq hpq hyt)).2 (Or.inl hy)
    · dsimp only at he
      rw [hpunct, ← hΦK y hy] at he
      have he' : DT.torus pq.2.1 (sheetFlip (sg pq).1 z, (lev pq : ℂ)) ∈ K' := by
        rw [← hR0, Φ.injective he]
        exact hy
      exact hN _ _ _ (by rw [ofReal_re]; linarith [hlevle pq]) he'
  have htubeX : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X := fun pq hpq => by
    refine disjoint_left.2 ?_
    rintro y (hy | ⟨z, -, rfl⟩) hyX
    · exact (hsolid pq hpq (htubeB pq hpq hy)).1.2 hyX
    · exact (htorusY pq _).2 hyX
  refine ⟨T, rfl, fun pq hpq => ⟨htubeX pq hpq, fun p => htorusY pq p, fun c w => ?_⟩,
    disjoint_left.2 fun y hy hyK => hK'stage y (Or.inl hyK) hy, ?_⟩
  · have hRY : ∀ p, R pq p ∈ Y := fun p => hDTY _ _
    have base : ∀ c₁ d : ℂ, d ∈ gaussLattice → IsNullIn Y (DT.torus pq.2.1) c₁ d 0 →
        IsNullIn Y (R pq) c₁ d 0 := fun c₁ d hd' hn => by
      obtain ⟨γ, hγ, hnull⟩ := hn.translate (DT.isTube _) (hDTY _) hd' c₁ (lev pq : ℂ)
      exact ⟨γ, fun s => (hγ s).trans (hR0 pq _).symm, hnull⟩
    have htube := T.isTube_torus pq hpq
    have conv : ∀ c₁ d : ℂ, (d = 1 ∨ d = Complex.I) → IsNullIn Y (R pq) c₁ d 0 →
        IsNullIn Y (T.torus pq) c d w := fun c₁ d hd' hn => by
      have h' := hn.comp_sheetFlip Φ.continuous hΦY hd' (sg pq).1 (sg pq).2
      rw [← funext (htorus pq)] at h'
      exact h'.translate htube (htorusY pq) (by obtain rfl | rfl := hd' <;> assumption) c w
    exact ⟨conv _ 1 (Or.inl rfl) (base _ 1 hone (DT.null_fst _)),
      conv _ Complex.I (Or.inr rfl) (base _ Complex.I hI (DT.null_snd _))⟩
  -- the spare tori kill the meridians
  refine T.isNegligible_iUnion_stage hXc hX.stages htubeX fun i => ?_
  have hstaged : ∀ z, Φ (DT.torus i (z, t i)) ∉ T.stagedPart := fun z hz => by
    obtain ⟨pq, hpq, (hy | ⟨z', -, he⟩) | ⟨a, ha, he⟩⟩ := mem_iUnion₂.1 hz
    · exact (hsolid pq hpq (htubeB pq hpq hy)).2 (Or.inr (mem_iUnion.2 ⟨i, z, rfl⟩))
    · dsimp only at he
      rw [hpunct] at he
      exact hne0 pq i _ z (t i) (by simpa using (ht i).le) (by rw [ofReal_re]; linarith [hLt i])
        (Φ.injective he)
    · refine (hsolid pq hpq ⟨(a, 0), ⟨?_, le_rfl, hh.le⟩, ?_⟩).2 (Or.inr (mem_iUnion.2 ⟨i, z, rfl⟩))
      · exact mem_closedBall_zero_iff.2 (hTρ ▸ mem_closedBall_zero_iff.1 ha)
      · simpa using he
  have hlow : ∀ᶠ w in 𝓝 (t i : ℂ),
      (∀ z, Φ (DT.torus i (z, w)) ∈ T.support → z ∈ gaussLattice) ∧
        Φ (DT.torus i (0, w)) ∈ T.disc i ∧ ∀ z, Φ (DT.torus i (z, w)) ∉ T.stagedPart := by
    have hcont : Continuous fun p : ℂ × ℂ => Φ (DT.torus i p) :=
      Φ.continuous.comp (DT.isTube i).contMDiff.continuous
    have hev : ∀ᶠ w in 𝓝 (t i : ℂ), ∀ z ∈ (fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), Φ (DT.torus i (z, w)) ∉ T.stagedPart :=
      hsquare.eventually_forall_of_forall_eventually fun z _ =>
        ((hcont.comp continuous_swap).tendsto ((t i : ℂ), z)).eventually
          (T.isCompact_stagedPart.isClosed.isOpen_compl.mem_nhds (hstaged z))
    filter_upwards [hev, continuous_re.continuousAt.eventually_lt continuousAt_const
      (show (t i : ℂ).re < 0 by simpa using ht i)] with w hw hw0
    refine ⟨fun z hz => DT.mem_support i z w hw0.le ((hΦsupp _).1 hz),
      (hd i _).2 (DT.mem_disc i w hw0.le), fun z hz => ?_⟩
    refine hw _ (mem_image_of_mem _ (show (Int.fract z.re, Int.fract z.im) ∈
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)) ?_
    convert hz using 2
    exact ((DT.isTube i).eq_iff _ _).2
      ⟨rfl, mem_gaussLattice.2 ⟨⟨⌊z.re⌋, by simp⟩, ⌊z.im⌋, by simp⟩⟩
  refine T.exists_hasNullMeridianAt_of_torus hXc
    (R := fun p => Φ (DT.torus i p))
    ((DT.isTube i).diffeomorph_comp Φ (hCU.trans inter_subset_right) hCid)
    (fun p => (hΦY (hDTY i p)).2) hlow
    (v := (ContinuousMap.inclusion fun y hy =>
      (⟨(hKvY i hy).1, hK'stage y (Or.inr (mem_iUnion.2 ⟨i, hy⟩))⟩ :
        y ∈ Y \ ⋃ j, T.stage j)).comp (γv i)) (fun s => ?_) ((hγvnull i).comp_right _)
  show (γv i (Circle.exp (2 * Real.pi * s)) : M) = _
  rw [hγv]
  exact (hΦK _ (Or.inr (mem_iUnion.2 ⟨i, hγv i s ▸ (γv i _).2⟩))).symm

end PlumbedDiscs

end DiscEmbedding
