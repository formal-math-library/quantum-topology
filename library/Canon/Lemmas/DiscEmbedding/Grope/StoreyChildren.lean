/-
Dual tori for the children of a stage of a storey.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Storey

/-!
# Children of a stage in a storey

When the stages of tubed discs are negligible off `X`, the lines of their tori null-homotopic
there, and what has already been built on the sockets of one kind is negligible off the stages,
discs on the sockets of the other kind have dual tori: the curves of the thin tori round the dual
parallels are loops of the tubes of tori pushed off all of these.

## Main results

* `DiscEmbedding.IsNullIn.of_isNegligible`: null lines off a negligible set stay null.
* `DiscEmbedding.IsTube.isNullIn_pushOff`: thin push-offs of a null circle are null.
* `DiscEmbedding.eventually_isNullIn_circleTorus_of_isNegligible`: the curves round a circle.
* `DiscEmbedding.TubedDiscs.exists_dualToriOf_socket_of_parallel`: the dual tori, from the nullity
  of the used parallels alone, so that `Xᶜ` may be a thin neighbourhood of what is built, of
  children given as discs or as stages.
* `DiscEmbedding.TubedDiscs.exists_dualTori_socket_of_parallel`: the case of discs.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

omit [ChartedSpace HM M] in
/-- A line null-homotopic in `Y` and off a negligible set is null-homotopic off it. -/
theorem IsNullIn.of_isNegligible {Y C : Set M} {R : ℂ × ℂ → M} {c d w : ℂ}
    (h : IsNullIn Y R c d w) (hC : IsNegligible Y C) (hoff : ∀ s : ℝ, R (c + s * d, w) ∉ C) :
    IsNullIn (Y \ C) R c d w := by
  obtain ⟨γ, hγ, hnull⟩ := h
  have hmem : ∀ z, (γ z : M) ∉ C := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [show t = 2 * Real.pi * (t / (2 * Real.pi)) by field_simp, hγ]
    exact hoff _
  let γ' : C(Circle, ↥(Y \ C)) :=
    ⟨fun z => ⟨γ z, (γ z).2, hmem z⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  exact ⟨γ', hγ, hC γ' hnull⟩

/-- When a framed circle is null-homotopic in a set holding its thin tube, so are its push-offs in
that tube. -/
theorem IsTube.isNullIn_pushOff {K : ℂ × ℂ → M} (hK : IsTube J circlePeriods K) {Y : Set M}
    {r : ℝ} (hr : 0 < r) (hY : ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → K (z, w) ∈ Y)
    (h : IsNullIn Y K 0 1 0) {w : ℂ} (hw : ‖w‖ < r) : IsNullIn Y K 0 1 w := by
  obtain ⟨γ, hγ, hnull⟩ := h
  have hmem : ∀ q : unitInterval × unitInterval,
      K (((q.2 : ℝ) : ℂ), ((q.1 : ℝ) : ℂ) * w) ∈ Y := fun q => hY _ _ (by simpa using hr) (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg q.1.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) q.1.2.2).trans_lt hw)
  let F : C(unitInterval × unitInterval, ↥Y) :=
    ⟨fun q => ⟨_, hmem q⟩, (hK.contMDiff.continuous.comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨H, hH⟩ := FundamentalGroup.exists_cylinder_of_square F fun t => Subtype.ext <| by
    simpa [F] using (hK.apply_add (mem_circlePeriods.2 ⟨1, by simp⟩) 0 (((t : ℝ) : ℂ) * w)).symm
  set δ : C(Circle, ↥Y) :=
    H.comp ((ContinuousMap.const Circle (1 : unitInterval)).prodMk (ContinuousMap.id Circle)) with hδ
  have hγδ : γ.Homotopic δ := FundamentalGroup.homotopic_of_square F
    (fun t => Subtype.ext <| by
      simpa [F] using (hK.apply_add (mem_circlePeriods.2 ⟨1, by simp⟩) 0 (((t : ℝ) : ℂ) * w)).symm)
    (fun t => Subtype.ext (by rw [hγ]; simp [F])) fun t => hH 1 t
  refine ⟨δ, fun s => ?_, ?_⟩
  · have hexp : Circle.exp (2 * Real.pi * Int.fract s) = Circle.exp (2 * Real.pi * s) := by
      rw [Circle.exp_eq_exp]
      exact ⟨-⌊s⌋, by rw [← Int.self_sub_floor]; push_cast; ring⟩
    rw [← hexp, hδ]
    show (H (1, Circle.exp (2 * Real.pi *
      ((⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ : unitInterval) : ℝ))) : M) = _
    rw [hH]
    have h2 := hK.apply_add (mem_circlePeriods.2 ⟨⌊s⌋, rfl⟩) ((Int.fract s : ℝ) : ℂ) w
    rw [show ((Int.fract s : ℝ) : ℂ) + (⌊s⌋ : ℂ) = s from
      Complex.ext (by simp) (by simp)] at h2
    simpa [F] using h2.symm
  · obtain ⟨c, hc⟩ := hnull
    exact ⟨c, hγδ.symm.trans hc⟩

/-- The two curves of a thin torus round a framed circle die off a negligible set `C`, if the
circle is null-homotopic in a set holding its thin tube and in this tube `C` is the zero
section. -/
theorem eventually_isNullIn_circleTorus_of_isNegligible {K : ℂ × ℂ → M}
    (hK : IsTube J circlePeriods K) {Y C : Set M} (hC : IsNegligible Y C) {r : ℝ} (hr : 0 < r)
    (hY : ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → K (z, w) ∈ Y)
    (hflat : ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → K (z, w) ∈ C → w = 0)
    (hnull : IsNullIn Y K 0 1 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsNullIn (Y \ C) (circleTorus K η) (I / 2) 1 0 ∧
      IsNullIn (Y \ C) (circleTorus K η) (1 / 2) I 0 := by
  filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with η hηr (hη : 0 < η)
  have hr0 : circleRadii η 0 = (η : ℂ) := by
    refine Complex.ext ?_ ?_
    · simp [circleRadii, Real.sigmoid_zero]
      ring
    · simp [circleRadii]
  have htor : ∀ z : ℂ, circleTorus K η (z, 0) = K ((z.re : ℂ), polarPoint (η, z.im)) := fun z => by
    simp [circleTorus, circleTurn, hr0]
  have hoff : ∀ z : ℂ, circleTorus K η (z, 0) ∉ C := fun z hz => by
    rw [htor] at hz
    have h := hflat _ _ (by simpa using hr)
      ((norm_polarPoint (q := (η, z.im)) hη.le).trans_lt hηr) hz
    have h' := norm_polarPoint (q := (η, z.im)) hη.le
    rw [h, norm_zero] at h'
    exact hη.ne h'
  refine ⟨IsNullIn.of_isNegligible ?_ hC fun s => hoff _,
    IsNullIn.of_isNegligible ?_ hC fun s => hoff _⟩
  · -- the pushed circle
    obtain ⟨γ, hγ, h⟩ := hK.isNullIn_pushOff hr hY hnull (w := polarPoint (η, (1 / 2 : ℝ)))
      (by rw [norm_polarPoint (q := (η, _)) hη.le]; exact hηr)
    exact ⟨γ, fun s => (hγ s).trans (by simp [htor]), h⟩
  · -- the small circle round it shrinks into the middle
    have hshrink : ∀ t : unitInterval, ∀ z : Circle,
        K (((1 / 2 : ℝ) : ℂ), (((1 - (t : ℝ)) * η : ℝ) : ℂ) * z) ∈ Y := fun t z =>
      hY _ _ (by simpa using hr) (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (by linarith [t.2.2]) hη.le)]
        exact (mul_le_of_le_one_left hη.le (by linarith [t.2.1])).trans_lt hηr)
    have hcircle : ∀ z : Circle, K ((1 / 2 : ℝ), (η : ℂ) * z) ∈ Y := fun z => by
      simpa using hshrink 0 z
    set γ : C(Circle, ↥Y) := ⟨fun z => ⟨K ((1 / 2 : ℝ), (η : ℂ) * z), hcircle z⟩,
      Continuous.subtype_mk (hK.contMDiff.continuous.comp (by fun_prop)) _⟩
    refine ⟨γ, fun s => ?_, ⟨⟨K ((1 / 2 : ℝ), 0), by simpa using hshrink 1 1⟩, ⟨{
      toFun := fun p : unitInterval × Circle =>
        ⟨K ((1 / 2 : ℝ), (((1 - (p.1 : ℝ)) * η : ℝ) : ℂ) * p.2), hshrink _ _⟩
      continuous_toFun := Continuous.subtype_mk (hK.contMDiff.continuous.comp (by fun_prop)) _
      map_zero_left := fun z => Subtype.ext (by simp [γ])
      map_one_left := fun z => Subtype.ext (by simp) }⟩⟩⟩
    show K ((1 / 2 : ℝ), (η : ℂ) * (Circle.exp (2 * Real.pi * s) : ℂ)) = _
    simp [htor, polarPoint, circlePoint, Circle.coe_exp]

namespace TubedDiscs

variable {ι : Type*} [T2Space M] [Finite ι] (T : TubedDiscs J M ι)

/-- **Dual tori of the children of a stage of a storey.** The discs leave some sockets `s`; besides
`X` and the stages only `A` lies below them, which meets both only in sockets of the other kind
and in sockets which no disc leaves, so that children may also be built one after another.  Off
`X` only the parallel of the dual line a quarter before the socket has to be null-homotopic, so
`Xᶜ` may be a thin neighbourhood of the stages. The tori are dual to pieces `S j` which agree
with the discs near their circles, otherwise lie in the closed set `O` off the stages, and meet
the stages in the circles alone: the discs themselves, or stages made from them. -/
theorem exists_dualToriOf_socket_of_parallel {X : Set M} (hXc : IsClosed X) (s : Bool)
    {κ : Type*} [Finite κ] {f : κ → {pq // pq ∈ T.pairs}}
    (hnull : ∀ k, IsNullIn (J.interior M \ X) (T.torus (f k).1)
      ((1 + I) / 2 + (-(1 / 4) : ℝ) * if s then 1 else I) (if s then I else 1) 0)
    (hneg : IsNegligible (J.interior M \ X) (⋃ i, T.stage i))
    {A : Set M} (hAc : IsClosed A)
    (hAneg : IsNegligible ((J.interior M \ X) \ ⋃ i, T.stage i) A)
    (hf : Injective f)
    (hA : A ∩ (X ∪ ⋃ i, T.stage i) ⊆
      (⋃ pq : {pq // pq ∈ T.pairs}, range fun u : ℝ => T.socket (!s) pq ((u : ℂ), 0)) ∪
        ⋃ pq ∈ (range f)ᶜ, range fun u : ℝ => T.socket s pq ((u : ℂ), 0))
    {D : PlumbedDiscs J M κ} {S : κ → Set M} {O : Set M}
    (hX : ∀ j x, ‖x‖ ≤ 1 → D.toFun j (x, 0) ∈ S j → D.toFun j (x, 0) ∈ ⋃ i, T.stage i → ‖x‖ = 1)
    (hSc : ∀ j, IsClosed (S j)) (hSO : ∀ j, S j ⊆ D.disc j ∪ O)
    (hSD : ∀ j, ∃ δ > (0 : ℝ), ∀ y : ℂ, 1 - δ ≤ ‖y‖ → ‖y‖ ≤ 1 → D.toFun j (y, 0) ∈ S j)
    (hO : IsClosed O) (hOT : Disjoint O (⋃ i, T.stage i))
    (hcollar : ∀ k, D.HasCollar k (T.socket s (f k))) :
    Nonempty (DualToriOf J ((X ∪ ⋃ i, T.stage i) ∪ A) S) := by
  rw [union_right_comm]
  set a : ℂ := if s then 1 else I with ha
  set b : ℂ := if s then I else 1 with hb
  set u : ℂ := if s then 1 else -1
  have hab : a = 1 ∧ b = I ∨ a = I ∧ b = 1 := by cases s <;> simp [a, b]
  have hu : u ≠ 0 := by cases s <;> simp [u]
  set p₀ : ℂ := (1 + I) / 2 + (-(1 / 4) : ℝ) * a
  -- the dual parallel is on the punctured torus, off the sockets
  have hpunct : ∀ (k : κ) (x : ℝ), T.torus (f k).1 (p₀ + b * x, 0) ∈ T.punctured (f k).1 :=
    fun k x => ⟨_, fun l hl => T.tubeRadius_pos.2.2.le.trans
      (quarter_le_norm_parallel_sub hab x hl), rfl⟩
  have hline : ∀ (k : κ) (x : ℝ), T.torus (f k).1 (p₀ + b * x, 0) ∉ X ∪ A := by
    rintro k x (hx | hx)
    · obtain ⟨γ, hγ, -⟩ := hnull k
      have h := (γ (Circle.exp (2 * Real.pi * x))).2.2
      rw [hγ, mul_comm (x : ℂ) b] at h
      exact h hx
    · rcases hA ⟨hx, Or.inr (mem_iUnion.2 ⟨(f k).1.1.1,
        T.mem_stage_iff.2 (Or.inr ⟨_, (f k).2, rfl, Or.inr (hpunct k x)⟩)⟩)⟩ with hA' | hA'
      swap
      · obtain ⟨pq, hpq, t, ht⟩ := mem_iUnion₂.1 hA'
        replace ht : T.torus pq.1 ((1 + I) / 2 + a * t, 0) = T.torus (f k).1 (p₀ + b * x, 0) := by
          refine Eq.trans ?_ ht
          cases s <;> simp [socket, gridCircle, a]
        exact T.torus_disjoint _ pq.2 _ (f k).2
          (fun he => hpq ⟨k, Subtype.ext he.symm⟩) _ _ ht
      obtain ⟨pq, t, ht⟩ := mem_iUnion.1 hA'
      replace ht : T.torus pq.1 ((1 + I) / 2 + b * t, 0) = T.torus (f k).1 (p₀ + b * x, 0) := by
        refine (Eq.trans ?_ ht)
        cases s <;> simp [socket, gridCircle, b]
      obtain ⟨pq, hpq⟩ := pq
      by_cases he : pq = (f k).1
      · subst he
        obtain ⟨-, hl⟩ := ((T.isTube_torus _ (f k).2).eq_iff _ _).1 ht
        obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
        have key : ∀ j : ℤ, (j : ℝ) ≠ -(1 / 4) := fun j hj => by
          have h1 : (j : ℝ) * 4 = ((-1 : ℤ) : ℝ) := by push_cast; linarith
          have h2 : j * 4 = -1 := by exact_mod_cast h1
          omega
        cases s
        · simp [p₀, a, b] at hn
          exact key n (by linarith)
        · simp [p₀, a, b] at hm
          exact key m (by linarith)
      · exact T.torus_disjoint _ hpq _ (f k).2 he _ _ ht
  -- the curves of the tori round the parallel
  have hK : ∀ k, IsTube J circlePeriods
      (gridCircle (fun p => T.torus (f k).1 (p.1, u * p.2)) p₀ b (1 / 4)) := fun k =>
    ((T.isTube_torus _ (f k).2).smul_fibre hu).gridCircle _
      (by cases s <;> simp [b]) (by norm_num) (by norm_num)
  have hcurves : ∀ k, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsNullIn (J.interior M \ ((X ∪ A) ∪ ⋃ i, T.stage i))
        (circleTorus (gridCircle (fun p => T.torus (f k).1 (p.1, u * p.2)) p₀ b (1 / 4)) η)
        (Complex.I / 2) 1 0 ∧
      IsNullIn (J.interior M \ ((X ∪ A) ∪ ⋃ i, T.stage i))
        (circleTorus (gridCircle (fun p => T.torus (f k).1 (p.1, u * p.2)) p₀ b (1 / 4)) η)
        (1 / 2) Complex.I 0 := by
    intro k
    set R : ℂ × ℂ → M := fun p => T.torus (f k).1 (p.1, u * p.2)
    set K := gridCircle R p₀ b (1 / 4)
    obtain ⟨S, hS, hsub, hoff⟩ := T.exists_closed_parallel (hXc.union hAc) (f k).2 hab (hline k)
    obtain ⟨r, hr, hmem⟩ := (hK k).exists_circle_mem (hS.isOpen_compl.inter hXc.isOpen_compl)
      fun x => ⟨by simpa [K, R, gridCircle, p₀] using hoff x,
        by simpa [K, R, gridCircle, p₀] using fun h => hline k x (Or.inl h)⟩
    rw [show J.interior M \ ((X ∪ A) ∪ ⋃ i, T.stage i) =
      (J.interior M \ X) \ ((⋃ i, T.stage i) ∪ A) by
        rw [Set.sdiff_sdiff, union_assoc, union_comm A (⋃ i, T.stage i)]]
    refine eventually_isNullIn_circleTorus_of_isNegligible (hK k) (hneg.union hAneg) hr
      (fun z w hz hw => ⟨(hK k).mem_interior _, (hmem z w hz hw).2⟩)
      (fun z w hz hw hC => ?_) ?_
    · rcases hsub (hC.elim (fun h => Or.inr h) (fun h => Or.inl (Or.inr h))) with ⟨z', he⟩ | h
      · obtain ⟨h0, -⟩ := ((T.isTube_torus _ (f k).2).eq_iff _ _).1 he
        exact (mul_eq_zero.1 h0.symm).resolve_left hu
      · exact absurd h (hmem z w hz hw).1
    · obtain ⟨γ, hγ, h⟩ := hnull k
      exact ⟨γ, fun x => (hγ x).trans (by simp [gridCircle, p₀, a, b, mul_comm]), h⟩
  refine (T.exists_dualToriOf (hXc.union hAc) (f := fun k => (f k).1)
    (Subtype.val_injective.comp hf) (fun k => (f k).2) hab hu hline hX hSc hSO hSD
    (fun k => ⟨1 / 4, hcollar k⟩) (fun k ε₀ hε₀ => ?_) (fun k ε₀ hε₀ => ?_) hO
    fun k x hx => disjoint_left.1 hOT hx (mem_iUnion.2 ⟨(f k).1.1.1,
      T.mem_stage_iff.2 (Or.inr ⟨_, (f k).2, rfl, Or.inr (hpunct k x)⟩)⟩)).nonempty
  · obtain ⟨η, ⟨h1, -⟩, hη⟩ := ((hcurves k).and (Ioo_mem_nhdsGT hε₀)).exists
    exact ⟨η, hη, h1⟩
  · obtain ⟨η, ⟨-, h2⟩, hη⟩ := ((hcurves k).and (Ioo_mem_nhdsGT hε₀)).exists
    exact ⟨η, hη, h2⟩

/-- **Dual tori of the child discs of a stage of a storey**: of the discs only their collars matter
and that they meet the stages in their boundaries alone. -/
theorem exists_dualTori_socket_of_parallel {X : Set M} (hXc : IsClosed X) (s : Bool)
    {κ : Type*} [Finite κ] {f : κ → {pq // pq ∈ T.pairs}}
    (hnull : ∀ k, IsNullIn (J.interior M \ X) (T.torus (f k).1)
      ((1 + I) / 2 + (-(1 / 4) : ℝ) * if s then 1 else I) (if s then I else 1) 0)
    (hneg : IsNegligible (J.interior M \ X) (⋃ i, T.stage i))
    {A : Set M} (hAc : IsClosed A)
    (hAneg : IsNegligible ((J.interior M \ X) \ ⋃ i, T.stage i) A)
    (hf : Injective f)
    (hA : A ∩ (X ∪ ⋃ i, T.stage i) ⊆
      (⋃ pq : {pq // pq ∈ T.pairs}, range fun u : ℝ => T.socket (!s) pq ((u : ℂ), 0)) ∪
        ⋃ pq ∈ (range f)ᶜ, range fun u : ℝ => T.socket s pq ((u : ℂ), 0))
    {D : PlumbedDiscs J M κ}
    (hX : ∀ j x, ‖x‖ ≤ 1 → D.toFun j (x, 0) ∈ ⋃ i, T.stage i → ‖x‖ = 1)
    (hcollar : ∀ k, D.HasCollar k (T.socket s (f k))) :
    Nonempty (DualTori J ((X ∪ ⋃ i, T.stage i) ∪ A) D) :=
  T.exists_dualToriOf_socket_of_parallel hXc s hnull hneg hAc hAneg hf hA (D := D) (O := ∅)
    (fun j x hx _ => hX j x hx)
    (fun j => ((isCompact_closedBall 0 1).image_of_continuousOn
      ((D.contMDiffOn j).continuousOn.comp (by fun_prop) fun y hy =>
        ⟨closedBall_subset_ball one_lt_two hy, by simpa using D.radius_pos⟩)).isClosed)
    (fun _ => subset_union_left)
    (fun j => ⟨1, one_pos, fun y _ hy => ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩⟩)
    isClosed_empty (empty_disjoint _) hcollar

end TubedDiscs

end DiscEmbedding
