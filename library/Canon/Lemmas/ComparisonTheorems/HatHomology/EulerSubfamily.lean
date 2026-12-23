/-
The Euler measure of a function that jumps along some of the circles only.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.ArcWindings
import Canon.Lemmas.FloerAnalysis.BP.Erase
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomainOne
import Canon.Lemmas.FloerAnalysis.CLS.SectionDegree
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.FloerAnalysis.IND.IndexFormula
import Canon.Lemmas.FloerAnalysis.IND.RegionSection
import Canon.Lemmas.FloerAnalysis.SpinClass.TurnFunctions
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Extension
import Canon.Lemmas.Topology.DiscBoundary

/-!
# Euler measures and subfamilies of circles

A domain that jumps along some of the circles of two crossing families only has the same Euler
measure for the families of these circles: the other circles cut its regions into smaller ones
without a change.

## Main results

* `ComparisonTheorems.HatHomology.eulerMeasure_comp`: the Euler measures agree.
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff Real

namespace ComparisonTheorems.HatHomology

open HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk FloerAnalysis
  FloerTheory.TorsionNonvanishing

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Some curves of a family form a family. -/
theorem isCurveFamily_comp {d e : ℕ} {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {u : Fin e → Fin d} (hu : Injective u) : IsCurveFamily (c ∘ u) :=
  ⟨fun k => hc.injective (u k), fun _ _ h => hc.disjoint (hu.ne h), fun k => hc.contMDiff (u k),
    fun k => hc.velocity_ne_zero (u k)⟩

/-- Along a coordinate circle the quotient of two quartic sections winds by the difference of their
windings. -/
theorem hasWinding_section_div {σ τ : S → ℂ} {q : S} {r : ℝ} (hr : 0 ≤ r)
    (hball : closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target) {m l : ℤ}
    (hσ : HasWinding (fun z => IND.quarticComponent σ (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * z))) m)
    (hτ : HasWinding (fun z => IND.quarticComponent τ (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * z))) l)
    (hc : ContinuousOn (fun x => σ x / τ x) ((chartAt ℂ q).symm '' sphere (chartAt ℂ q q) r))
    (h0 : ∀ x ∈ (chartAt ℂ q).symm '' sphere (chartAt ℂ q q) r, σ x / τ x ≠ 0) :
    HasWinding (fun z => σ ((chartAt ℂ q).symm (chartAt ℂ q q + r * z)) /
      τ ((chartAt ℂ q).symm (chartAt ℂ q q + r * z))) (m - l) := by
  set c := chartAt ℂ q
  have hm : MapsTo (fun z : ℂ => c q + r * z) (sphere 0 1) (sphere (c q) r) := fun z hz => by
    simp [mem_sphere_zero_iff_norm.1 hz, abs_of_nonneg hr]
  obtain ⟨k, hk⟩ := exists_hasWinding (g := fun z => (fun x => σ x / τ x) (c.symm (c q + r * z)))
    (hc.comp ((c.continuousOn_symm.mono (sphere_subset_closedBall.trans hball)).comp (by fun_prop)
        hm)
      fun z hz => mem_image_of_mem _ (hm hz))
      fun z hz => h0 _ (mem_image_of_mem _ (hm (mem_sphere_zero_iff_norm.2 hz)))
  have he := ((hτ.mul hk).congr fun z hz => ?_).unique hσ
  · rwa [show k = m - l by linarith] at hk
  · have hne : τ (c.symm (c q + r * z)) ≠ 0 := fun h => h0 _
      (mem_image_of_mem _ (hm (mem_sphere_zero_iff_norm.2 hz))) (by simp [h])
    simp only [IND.quarticComponent]
    field_simp

variable [RiemannSurface S]

/-- **The jumps at the other circles.**  Let a function be locally constant off a circle and a
closed set `B`, and let it jump across the circle by the passages of an arc with ends in `B`, except
perhaps at finitely many points.  Then it jumps so at all the points off `B`. -/
theorem hasJump_crossCount {c : Circle → S} (hc : Injective c)
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {B F : Set S} (hB : IsClosed B) (hF : F.Finite) {g : S → ℤ}
    (hg : ∀ p ∉ range c, p ∉ B → ∀ᶠ z in 𝓝 p, g z = g p) {s t : ℝ} (hs : c (Circle.exp s) ∈ B)
    (ht : c (Circle.exp t) ∈ B)
    (hjump : ∀ θ, c (Circle.exp θ) ∉ F → HasJump g c θ (crossCount θ s t)) {θ : ℝ}
    (hθ : c (Circle.exp θ) ∉ B) : HasJump g c θ (crossCount θ s t) := by
  have hne : ∀ {r}, c (Circle.exp r) ∈ B → ¬SpinClass.IsAngle r θ := fun hr h =>
    hθ (Circle.exp_eq_exp.2 h ▸ hr)
  obtain ⟨n, -, hn⟩ := exists_eventually_hasJump hc hc' hv (mem_chart_source ℂ (c (Circle.exp θ)))
    (f := g) (by
      filter_upwards [hB.isOpen_compl.mem_nhds hθ] with y hy hyc
      exact hg y hyc hy)
  obtain ⟨r, ⟨hr, hr'⟩, hrF⟩ := (((hn.and (SpinClass.eventually_crossCount_eq (hne hs)
    (hne ht))).filter_mono (nhdsWithin_le_nhds (s := {θ}ᶜ))).and
      (SmallTranslate.eventually_notMem_of_finite hc hF θ)).exists
  rw [← hr', ← hr.1.unique (hjump r hrF)]
  exact hn.self_of_nhds.1

variable [CompactSpace S] [Nonempty S] {d e : ℕ} {a b : Fin d → Circle → S}

/-- **Euler measures and subfamilies.**  Let the domain of a class be locally constant off some of
the circles of two crossing families, and let the points of the ends on these circles be crossings
of them.  Then it has the same Euler measure for the families of these circles. -/
theorem eulerMeasure_comp (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    {u v : Fin e → Fin d} (hu : Injective u) (hv : Injective v) {x y : SymmetricProductSpace S d}
    (hxy : ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
      (p ∈ ⋃ i, range (a (u i)) ↔ p ∈ ⋃ i, range (b (v i))))
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {g : S → ℤ}
    (hφ : IsDomain (range ∘ a) (range ∘ b) φ g)
    (hg : ∀ p ∉ (⋃ i, range (a (u i))) ∪ ⋃ i, range (b (v i)), ∀ᶠ z in 𝓝 p, g z = g p) :
    eulerMeasure (range ∘ a) (range ∘ b) g = eulerMeasure (range ∘ a ∘ u) (range ∘ b ∘ v) g := by
  classical
  have ha' := isCurveFamily_comp ha hu
  have hb' := isCurveFamily_comp hb hv
  have hab' : Crosses (a ∘ u) (b ∘ v) := fun i j => hab (u i) (v j)
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψc, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  obtain ⟨τ, Z', sgn', ψ', hτ, hzero', hsgn', hτa, hψ', hτb, hψc', hsum'⟩ :=
    RegionIndex.exists_quarticSection ha' hb' hab' (fun i => hsa (u i)) fun i => hsb (v i)
  have hsub : offCurves (range ∘ a) (range ∘ b) ⊆ offCurves (range ∘ a ∘ u) (range ∘ b ∘ v) :=
    compl_subset_compl.2 (union_subset_union
      (iUnion_subset fun i => subset_iUnion (range ∘ a) (u i))
      (iUnion_subset fun i => subset_iUnion (range ∘ b) (v i)))
  have hZ := IND.zeros_subset_offCurves ha hb hzero hσa hσb
  have hZ' := IND.zeros_subset_offCurves ha' hb' hzero' hτa hτb
  have hopen : IsOpen (offCurves (range ∘ a ∘ u) (range ∘ b ∘ v)) :=
    isOpen_offCurves ha'.isClosed_range hb'.isClosed_range
  set P := Z ∪ Z'
  have hP : ∀ q ∈ P, q ∈ offCurves (range ∘ a ∘ u) (range ∘ b ∘ v) := fun q hq =>
    (Finset.mem_union.1 hq).elim (fun h => hsub (hZ h)) fun h => hZ' h
  have hh : ∀ p ∉ P, ContinuousAt (fun x => σ x / τ x) p ∧ σ p / τ p ≠ 0 := fun p hp => by
    rw [Finset.mem_union, not_or] at hp
    have hτp : τ p ≠ 0 := fun e => hp.2 ((hzero' p).1 e)
    refine ⟨?_, div_ne_zero (fun e => hp.1 ((hzero p).1 e)) hτp⟩
    set c := chartAt ℂ p
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
    have hps := mem_chart_source ℂ p
    have hd : ∀ x ∈ c.source, deriv (c ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ^ 4 ≠ 0 :=
      fun x hx => pow_ne_zero _ (ChartChange.deriv_ne_zero
        (IsManifold.chart_mem_maximalAtlas x) hc (mem_chart_source ℂ x) hx)
    refine (((hσ c hc).continuousAt (c.open_source.mem_nhds hps)).div
      ((hτ c hc).continuousAt (c.open_source.mem_nhds hps)) (mul_ne_zero (hd p hps) hτp)).congr ?_
    filter_upwards [c.open_source.mem_nhds hps] with x hx
    exact mul_div_mul_left _ _ (hd x hx)
  -- small discs round the points
  obtain ⟨O, hO, hOdisj⟩ := P.finite_toSet.t2_separation
  have hrad : ∀ q : S, ∃ r : ℝ, q ∈ P → 0 < r ∧ closedBall (chartAt ℂ q q) r ⊆
      (chartAt ℂ q).target ∩
        (chartAt ℂ q).symm ⁻¹' (O q ∩ offCurves (range ∘ a ∘ u) (range ∘ b ∘ v)) := fun q => by
    by_cases hq : q ∈ P
    · obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
        ((chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q))
        (((chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)).preimage_mem_nhds
          (((hO q).2.inter hopen).mem_nhds (by
            rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
            exact ⟨(hO q).1, hP q hq⟩))))
      exact ⟨r, fun _ => ⟨hr, hrs⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose r hr using hrad
  have hball : ∀ q ∈ P, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target :=
    fun q hq => ⟨(hr q hq).1, (hr q hq).2.trans inter_subset_left⟩
  have hdisc : ∀ q ∈ P, (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) ⊆
      O q ∩ offCurves (range ∘ a ∘ u) (range ∘ b ∘ v) := fun q hq =>
    image_subset_iff.2 ((hr q hq).2.trans inter_subset_right)
  have honly : ∀ q ∈ P, ∀ p ∈ P,
      p ∈ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) → p = q := fun q hq p hp hpq =>
    by_contra fun hne => Set.disjoint_left.1 (hOdisj hp hq hne) (hO p).1 (hdisc q hq hpq).1
  have hwind : ∀ q ∈ P, HasWinding (fun z => (fun x => σ x / τ x)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z)))
      ((if q ∈ Z then sgn q else 0) - if q ∈ Z' then sgn' q else 0) := fun q hq => by
    obtain ⟨hr, hb'⟩ := hball q hq
    have hsph : ∀ x ∈ (chartAt ℂ q).symm '' sphere (chartAt ℂ q q) (r q), x ∉ P := by
      rintro _ ⟨w, hw, rfl⟩ hP'
      have := congrArg (chartAt ℂ q) (honly q hq _ hP' ⟨w, sphere_subset_closedBall hw, rfl⟩)
      rw [(chartAt ℂ q).right_inv (hb' (sphere_subset_closedBall hw))] at this
      exact ne_of_mem_sphere hw hr.ne' this
    exact hasWinding_section_div hr.le hb'
      (hasWinding_quarticComponent hσ hzero hsgn hr hb' fun p hp hpq =>
        honly q hq p (Finset.mem_union_left _ hp) hpq)
      (hasWinding_quarticComponent hτ hzero' hsgn' hr hb' fun p hp hpq =>
        honly q hq p (Finset.mem_union_right _ hp) hpq)
      (fun x hx => (hh x (hsph x hx)).1.continuousWithinAt) fun x hx => (hh x (hsph x hx)).2
  -- the angle of the quotient along the circles
  set ϑ : Fin e ⊕ Fin e → ℝ → ℝ := Sum.elim (fun _ _ => 0)
    fun k θ => ψ (b (v k) (Circle.exp θ)) - ψ' (b (v k) (Circle.exp θ))
  have hϑ : ∀ k, Continuous (ϑ k) := by
    rintro (k | k)
    · exact continuous_const
    · have := (hb.continuous (v k)).comp Circle.exp.continuous
      exact (hψ.comp this).sub (hψ'.comp this)
  have hang : ∀ k θ, Complex.exp (ϑ k θ * Complex.I) =
      (fun x => σ x / τ x) (Sum.elim (a ∘ u) (b ∘ v) k (Circle.exp θ)) /
        ‖(fun x => σ x / τ x) (Sum.elim (a ∘ u) (b ∘ v) k (Circle.exp θ))‖ := by
    have key : ∀ (x : S) (w : ℂ) (α β ρ ρ' : ℝ), w ≠ 0 → 0 < ρ → 0 < ρ' →
        σ x = ρ * w * Complex.exp (α * Complex.I) → τ x = ρ' * w * Complex.exp (β * Complex.I) →
        Complex.exp ((α - β : ℝ) * Complex.I) = σ x / τ x / ‖σ x / τ x‖ := by
      intro x w α β ρ ρ' hw hρ hρ' hσx hτx
      have h : σ x / τ x = Complex.exp (Real.log (ρ / ρ') + (α - β : ℝ) * Complex.I) := by
        rw [hσx, hτx, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (div_pos hρ hρ'),
          Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        have := Complex.exp_ne_zero (β * Complex.I)
        have : (ρ' : ℂ) ≠ 0 := by exact_mod_cast hρ'.ne'
        push_cast
        field_simp
      rw [h, Complex.exp_div_norm_exp]
      congr 3
      simp
    rintro (k | k) θ
    · obtain ⟨ρ, hρ, e⟩ := hσa (u k) (Circle.exp θ)
      obtain ⟨ρ', hρ', e'⟩ := hτa k (Circle.exp θ)
      simpa [ϑ] using key _ _ 0 0 ρ ρ' (pow_ne_zero 4 (ha'.velocity_ne_zero k (Circle.exp θ))) hρ
        hρ' (by simpa using e) (by simpa using e')
    · obtain ⟨ρ, hρ, e⟩ := hσb (v k) (Circle.exp θ)
      obtain ⟨ρ', hρ', e'⟩ := hτb k (Circle.exp θ)
      exact key _ _ _ _ ρ ρ' (pow_ne_zero 4 (hb'.velocity_ne_zero k (Circle.exp θ))) hρ hρ' e e'
  have hdc : ∀ q ∈ P, ∀ k, Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
      (range (Sum.elim (a ∘ u) (b ∘ v) k)) := by
    refine fun q hq k => Set.disjoint_left.2 fun p hp hk => (hdisc q hq hp).2 ?_
    rcases k with k | k
    exacts [Or.inl (mem_iUnion.2 ⟨k, hk⟩), Or.inr (mem_iUnion.2 ⟨k, hk⟩)]
  -- the jumps of the function along the circles
  obtain ⟨sa, ta, sb, tb, hsa', hta, hsb', htb, hA, hB⟩ := exists_boundary_jumps ha hb hφ
  set c : Fin e ⊕ Fin e → Circle → S := Sum.elim (a ∘ u) (b ∘ v)
  set s : Fin e ⊕ Fin e → ℝ := Sum.elim (sa ∘ u) (sb ∘ v)
  set t : Fin e ⊕ Fin e → ℝ := Sum.elim (ta ∘ u) (tb ∘ v)
  have hc := isArrangement_sum_elim ha' hb' hab'
  have hmem : ∀ {z : SymmetricProductSpace S d} {γ : Fin d → Circle → S} {r : Fin d → ℝ},
      SymmetricProductSpace.mk (fun k => γ k (Circle.exp (r k))) = z → ∀ k,
        γ k (Circle.exp (r k)) ∈ SymmetricProductSpace.points z := fun h k => by
    rw [← h, SymmetricProductSpace.mem_points_mk]
    exact ⟨k, rfl⟩
  have hends : ∀ k, (∃ j ≠ k, c k (Circle.exp (s k)) ∈ range (c j)) ∧
      ∃ j ≠ k, c k (Circle.exp (t k)) ∈ range (c j) := by
    have h1 : ∀ {i p}, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
        p ∈ range (a (u i)) → ∃ j ≠ Sum.inl i, p ∈ range (c j) := fun hp hi => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((hxy _ hp).1 (mem_iUnion.2 ⟨_, hi⟩))
      exact ⟨Sum.inr j, Sum.inr_ne_inl, hj⟩
    have h2 : ∀ {i p}, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
        p ∈ range (b (v i)) → ∃ j ≠ Sum.inr i, p ∈ range (c j) := fun hp hi => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((hxy _ hp).2 (mem_iUnion.2 ⟨_, hi⟩))
      exact ⟨Sum.inl j, Sum.inl_ne_inr, hj⟩
    rintro (k | k)
    · exact ⟨h1 (Or.inl (hmem hsa' (u k))) (mem_range_self _),
        h1 (Or.inr (hmem hta (u k))) (mem_range_self _)⟩
    · exact ⟨h2 (Or.inr (hmem hsb' (v k))) (mem_range_self _),
        h2 (Or.inl (hmem htb (v k))) (mem_range_self _)⟩
  have hjump : ∀ k θ, (∀ j, j ≠ k → c k (Circle.exp θ) ∉ range (c j)) →
      HasJump g (c k) θ (crossCount θ (s k) (t k)) := by
    intro k θ hk
    have hB' : IsClosed (⋃ j : {j // j ≠ k}, range (c j)) :=
      isClosed_iUnion_of_finite fun j => (isCompact_range (hc.continuous j)).isClosed
    have hin : ∀ {p}, (∃ j ≠ k, p ∈ range (c j)) → p ∈ ⋃ j : {j // j ≠ k}, range (c j) :=
      fun ⟨j, hj, hp⟩ => mem_iUnion.2 ⟨⟨j, hj⟩, hp⟩
    refine hasJump_crossCount (hc.injective k) (hc.contMDiff k) (hc.velocity_ne_zero k) hB'
      (finite_curves_inter ha hb hab) (fun p hp hpB => hg p fun h => ?_) (hin (hends k).1)
      (hin (hends k).2) (fun r hr => ?_) fun h => ?_
    · obtain ⟨j, hj⟩ : ∃ j, p ∈ range (c j) := by
        rcases h with h | h <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exacts [⟨Sum.inl j, hj⟩, ⟨Sum.inr j, hj⟩]
      exact hpB (hin ⟨j, fun e => hp (e ▸ hj), hj⟩)
    · rcases k with k | k
      · exact hA (u k) r fun j hj => hr ⟨mem_iUnion.2 ⟨u k, _, rfl⟩, mem_iUnion.2 ⟨j, hj⟩⟩
      · exact hB (v k) r fun j hj => hr ⟨mem_iUnion.2 ⟨j, hj⟩, mem_iUnion.2 ⟨v k, _, rfl⟩⟩
    · obtain ⟨⟨j, hj⟩, hp⟩ := mem_iUnion.1 h
      exact hk j hj hp
  have hmain := sum_winding_mul_eq_sum_angle hc (g := g) (fun p hp => hg p fun h => hp <| by
      rcases h with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exacts [mem_iUnion.2 ⟨Sum.inl k, hk⟩, mem_iUnion.2 ⟨Sum.inr k, hk⟩])
    (fun k θ hk _ _ => hjump k θ hk)
    (fun p hp => (hh p hp).1.continuousWithinAt) (fun p hp => (hh p hp).2) hball
    (fun p hp q hq hne => (hOdisj hp hq hne).mono (fun z hz => (hdisc p hp hz).1)
      fun z hz => (hdisc q hq hz).1) hdc hwind hϑ hang
  have hend : ∀ k θ, (∃ j ≠ k, c k (Circle.exp θ) ∈ range (c j)) → ϑ k θ = 0 := by
    rintro (k | k) θ ⟨j | j, hj, hp⟩
    · rfl
    · rfl
    · obtain ⟨z, hz⟩ := hp
      exact sub_eq_zero.2 ((hψc _ _ _ _ hz).trans (hψc' j k z (Circle.exp θ) hz).symm)
    · exact absurd hp (disjoint_left.1 (hb'.disjoint fun e => hj (congrArg Sum.inr e.symm))
        (mem_range_self _))
  have hconst : ∀ {n : ℕ} {a' b' : Fin n → Set S}, offCurves a' b' ⊆
      offCurves (range ∘ a ∘ u) (range ∘ b ∘ v) → ∀ R ∈ regions a' b', ∀ s ∈ R,
        g s = regionValue g R := by
    rintro n a' b' h _ ⟨q, -, rfl⟩ s hs
    have hc : ∀ x ∈ connectedComponentIn (offCurves a' b') q, g x = g q := fun x hx =>
      BP.eq_of_mem_connectedComponentIn (fun p hp => hg p (h hp)) hx
    have hne : (connectedComponentIn (offCurves a' b') q).Nonempty := ⟨s, hs⟩
    rw [regionValue, dif_pos hne, hc s hs, hc _ hne.some_mem]
  have h1 := IND.sum_mul_eq_four_mul_eulerMeasure (hconst hsub) hZ hsum
  have h2 := IND.sum_mul_eq_four_mul_eulerMeasure (hconst subset_rfl) hZ' hsum'
  have h3 : ∑ q ∈ Z, sgn q * g q = ∑ q ∈ Z', sgn' q * g q := by
    simp only [hend _ _ (hends _).1, hend _ _ (hends _).2, sub_self, Finset.sum_const_zero,
      mul_eq_zero, Int.cast_eq_zero, Real.pi_ne_zero, OfNat.ofNat_ne_zero, false_or, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_mem, or_false] at hmain
    rwa [Finset.inter_eq_right.2 Finset.subset_union_left,
      Finset.inter_eq_right.2 Finset.subset_union_right, sub_eq_zero] at hmain
  rw [h3, h2] at h1
  linarith

end ComparisonTheorems.HatHomology
