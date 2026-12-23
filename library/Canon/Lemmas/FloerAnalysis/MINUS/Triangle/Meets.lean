/-
Where the energy of triangles concentrates they meet the region of a basepoint.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramEnergy
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Concentration
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Windows
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSmallEnergy

/-!
# Points of concentration of triangles meet the divisor of a basepoint

In every turned and translated chart a holomorphic triangle is tamed with one constant and meets
the diagonal at isolated points.  So a small square about which its values avoid small open
sets in the regions of the basepoints carries little energy, and about a point of concentration
the triangles of a subsequence eventually meet every such set of one basepoint.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_taming_cornerForm`: one constant for all charts.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_meetsNear_of_concentration`: the meeting.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_forall_meetsNear`: finitely many points.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open FamilySpace (Family)

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)

include hij hjl hil hab hbc hac hfam in
/-- A triangle meets the diagonal at isolated points of the open strip. -/
theorem eventually_nodup_triangle {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : D.TriClass x y v} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) {z : ℝ × ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    ∀ᶠ w in 𝓝[≠] z,
      (SymmetricProductSpace.points (cornerForm 1 (diskExtension u) w)).Nodup := by
  obtain ⟨hV, hdiag, -, -⟩ := Δ.data_conditions
  have hsol := (Δ.isStripSolution_triangle hfam hu
    (Δ.triangle_regularity hij hjl hil hab hbc hac hfam hu).1).1
  have hUeq : upperDomain ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) = Ioo (0 : ℝ) 1 ×ˢ univ :=
    inter_eq_right.2 fun p hp => Or.inl hp.1.1
  refine eventually_nodup_strip hV hdiag (D.curve_disjoint l) isOpen_upperDomain
    (by rw [hUeq]; exact ((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPreconnected)
    hsol.contMDiffOn (fun w hw hwV => ?_) (c := (0, 1)) (Or.inr one_pos) (Or.inl rfl)
    (hsol.edge_zero 1 (Or.inr one_pos)) (by rw [hUeq]; exact hz)
  have hmem := mem_puncturedTriangle_of_mem_ball (z := discChart 1 ((w.1 : ℂ) + w.2 * I))
    (mem_ball_zero_iff.2 (norm_discChart_lt norm_one (by rw [re_coord]; exact hw.2.1)))
  have hpt := (hfam.2.1 _ hmem).1.2
  refine (eq_apply_of_add_apply_eq_zero _ (hpt.1.1 0 (left_mem_Icc.2 zero_le_one) _)
    (hsol.equation w hw)).trans ?_
  exact hpt.2.1 0 (left_mem_Icc.2 zero_le_one) _ hwV _

include hij hjl hil hab hbc hac hfam in
/-- **One constant for all charts.**  In every turned and translated chart the triangles are
tamed with one constant and meet the diagonal at isolated points of the open strip. -/
theorem exists_taming_cornerForm :
    ∃ C > 0, ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      {ψ : D.TriClass x y v} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ → ∀ {r : ℂ}, ‖r‖ = 1 → ∀ τ : ℝ,
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm r (diskExtension u)) τ) z ∧
        ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension u)) τ w)).Nodup := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C, hC, hCb⟩ := exists_taming_triangleFamily hg hV hdiag (ι := Unit) (K := fun _ => J)
    continuous_const (fun _ => hfam)
  refine ⟨C, hC, fun {x y v ψ u} hu {r} hr τ z hz => ⟨?_, ?_⟩⟩
  · have hsol := (Δ.isStripSolution_interior hfam hu hr).translate_preimage τ
    have hfun : (fun p : ℝ × ℝ => cornerForm r (diskExtension u) (p + (0, τ))) =
        Bubble.shiftTime (cornerForm r (diskExtension u)) τ := funext fun p =>
      congrArg (cornerForm r (diskExtension u)) (Prod.ext (by simp) rfl)
    rw [hfun] at hsol
    have hmem := mem_puncturedTriangle_of_mem_ball
      (z := discChart r (((z + (0, τ)).1 : ℂ) + (z + (0, τ)).2 * I))
      (mem_ball_zero_iff.2 (norm_discChart_lt hr (by simpa using hz.1)))
    have hpt := (hfam.2.1 _ hmem).1.2
    refine isTamedAt_of_equation (fun p hp a b hb => (hCb () _ hmem p hp a b hb).2)
      (eq_apply_of_add_apply_eq_zero _ (hpt.1.1 0 (left_mem_Icc.2 zero_le_one) _)
        (hsol.equation z ⟨⟨by simpa using hz.1, mem_univ _⟩, hz⟩))
  · set F : ℝ × ℝ → ℝ × ℝ := fun p =>
      Complex.equivRealProdCLM (stripInv (discChart r (p.1 + (p.2 + τ : ℝ) * I))) with hF
    have hball : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        discChart r (p.1 + (p.2 + τ : ℝ) * I) ∈ ball (0 : ℂ) 1 := fun p hp =>
      mem_ball_zero_iff.2 (norm_discChart_lt hr (by simpa using hp.1))
    have hFS : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), F p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
        discChart 1 ((F p).1 + (F p).2 * I) = discChart r (p.1 + (p.2 + τ : ℝ) * I) := fun p hp => by
      have hn := mem_ball_zero_iff.1 (hball p hp)
      refine ⟨⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
      · simpa [hF] using re_stripInv_pos hn
      · simpa [hF] using re_stripInv_lt_one hn
      · rw [discChart, one_mul]
        simp only [hF, Complex.equivRealProdCLM_apply, re_add_im]
        exact stripMap_stripInv hn
    have hΩ : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have hFc : ContinuousOn F (Ioo (0 : ℝ) 1 ×ˢ univ) := by
      refine Complex.equivRealProdCLM.continuous.comp_continuousOn
        (continuousOn_stripInv.comp (fun p hp => ?_) fun p hp => ?_)
      · exact ((contDiffAt_discChart_coord (p := (p.1, p.2 + τ))
          (Ioo_subset_Icc_self hp.1)).continuousAt.comp
          (f := fun p : ℝ × ℝ => (p.1, p.2 + τ)) (by fun_prop)).continuousWithinAt
      · refine ⟨ball_subset_closedBall (hball p hp), fun h => ?_⟩
        have hn := mem_ball_zero_iff.1 (hball p hp)
        rcases h with h | h <;> rw [h] at hn <;> simp at hn
    have hinj : InjOn F (Ioo (0 : ℝ) 1 ×ˢ univ) := fun p hp q hq h => by
      have h' : discChart r ((p.1 : ℂ) + (p.2 + τ : ℝ) * I) =
          discChart r ((q.1 : ℂ) + (q.2 + τ : ℝ) * I) := by
        rw [← (hFS p hp).2, ← (hFS q hq).2, h]
      have h'' := injOn_discChart (fun h0 : r = 0 => by simp [h0] at hr)
        (show ((p.1 : ℂ) + (p.2 + τ : ℝ) * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 by
          simpa using hp.1)
        (show ((q.1 : ℂ) + (q.2 + τ : ℝ) * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 by
          simpa using hq.1) h'
      exact Prod.ext (by simpa using congrArg Complex.re h'')
        (by simpa using congrArg Complex.im h'')
    have hne : Tendsto F (𝓝[≠] z) (𝓝[≠] F z) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hFc.continuousAt (hΩ.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds hz), self_mem_nhdsWithin] with w hw hwz
      exact fun h => hwz (hinj hw hz h)
    filter_upwards [hne.eventually
      (Δ.eventually_nodup_triangle hij hjl hil hab hbc hac hfam hu (hFS z hz).1),
      nhdsWithin_le_nhds (hΩ.mem_nhds hz)] with w hw hwΩ
    simp only [cornerForm, (hFS w hwΩ).2] at hw
    exact hw

/-- **Concentration meets the divisor of a basepoint.**  Near a point at which the Dirichlet
integral of solutions for a pair of families concentrates, tamed with one constant and meeting
the diagonal at isolated points, the divisors eventually meet one of any choice of open sets in
the regions of the basepoints. -/
theorem eventually_exists_meets_of_concentration {a b : Fin N} (hne : a ≠ b) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e)
    {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {O : ℕ → Set (ℝ × ℝ)}
    {F : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) (F n) (O n)
      (v n))
    {C : ℝ} (hC : 0 < C)
    (hgood : ∀ n, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), IsTamedAt Δ.metric C (v n) z ∧
      ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points (v n w)).Nodup)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hwin : ∀ᶠ n in atTop, closedBall z δ₀ ⊆ O n) {q : ℝ} (hq : 0 < q)
    (hconc : ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal q ≤ squareIntegral (e ∘ v n) z r)
    {P : Fin D.k → Set D.Surface} (hPo : ∀ m, IsOpen (P m))
    (hP : ∀ m, (connectedComponentIn (⋃ c, familySet D.curve c)ᶜ (D.w m) ∩ P m).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ m, ∃ y ∈ closedBall z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      ∃ p ∈ P m, p ∈ SymmetricProductSpace.points (v n y) := by
  set δ' := min δ δ₀ with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ hδ₀
  have hwN : ∀ i : Fin (D.pair a b hne).k, (connectedComponentIn
      ((⋃ k, range ((D.pair a b hne).lower k)) ∪ ⋃ k, range ((D.pair a b hne).upper k))ᶜ
        ((D.pair a b hne).w i) ∩ ⋃ m, P m).Nonempty := fun i => by
    refine (hP i).mono (inter_subset_inter (connectedComponentIn_mono _
      (compl_subset_compl.2 ?_)) (subset_iUnion P i))
    rintro p (hp | hp) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    · exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, hk⟩⟩
    · exact mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨k, hk⟩⟩
  obtain ⟨r, hr, hmain⟩ := (Δ.pairData a b hne).exists_small_energy_of_isolated
    (isOpen_iUnion hPo) hwN he hC (half_pos hδ'0) (half_pos hq)
  filter_upwards [hwin, hconc r hr] with n hn hn'
  by_contra hno
  push Not at hno
  have hsub : ball z δ' ⊆ O n := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (min_le_right _ _))).trans hn
  have h := hmain isOpen_ball ((hv n).contMDiffOn.mono (inter_subset_inter_left _ hsub))
    (fun w hw p hp hpP => (mem_iUnion.1 hpP).elim fun m hm =>
      hno m w ⟨closedBall_subset_closedBall (min_le_left _ _)
        (ball_subset_closedBall hw.1), hw.2⟩ p hm hp)
    (fun t ht => (hv n).edge_zero t (hsub ht)) (fun t ht => (hv n).edge_one t (hsub ht))
    (fun w hw => (hgood n w hw.2).2) (fun w hw => (hgood n w hw.2).1) z hz
    (closedBall_subset_ball (half_lt_self hδ'0)) r le_rfl
  exact absurd (hn'.trans h) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hq).2 (half_lt_self hq)))

/-- If for every choice of parameters eventually one of finitely many properties holds, then along
a subsequence one of them holds eventually for all its parameters. -/
theorem _root_.FloerAnalysis.exists_subseq_eventually_of_forall {ι : Type*} [Finite ι]
    {π : ι → Type*} {Q : ∀ i, π i → ℕ → Prop}
    (h : ∀ f : ∀ i, π i, ∀ᶠ n in atTop, ∃ i, Q i (f i) n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ i, ∀ p, ∀ᶠ n in atTop, Q i p (σ n) := by
  classical
  have := Fintype.ofFinite ι
  by_contra hno
  have hno' : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ i, ∃ p, ∃ᶠ n in atTop, ¬ Q i p (σ n) := by
    intro σ hσ i
    by_contra hc
    push Not at hc
    exact hno ⟨σ, hσ, i, hc⟩
  have hall : ∀ s : Finset ι, ∃ (σ : ℕ → ℕ) (f : ∀ i, π i), StrictMono σ ∧
      ∀ n, ∀ i ∈ s, ¬ Q i (f i) (σ n) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      choose f _ using hno' id strictMono_id
      exact ⟨id, f, strictMono_id, by simp⟩
    | insert a s has ih =>
      obtain ⟨σ, f, hσ, hf⟩ := ih
      obtain ⟨p, hp⟩ := hno' σ hσ a
      obtain ⟨τ, hτ, hτp⟩ := extraction_of_frequently_atTop hp
      refine ⟨σ ∘ τ, Function.update f a p, hσ.comp hτ, fun n i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Function.update_self]
        exact hτp n
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi has)]
        exact hf (τ n) i hi
  obtain ⟨σ, f, hσ, hf⟩ := hall Finset.univ
  obtain ⟨n, i, hi⟩ := (hσ.tendsto_atTop.eventually (h f)).exists
  exact hf n i (Finset.mem_univ i) hi

/-- Along a subsequence a point of concentration meets the whole region of one basepoint. -/
theorem exists_subseq_meetsNear_of_concentration {a b : Fin N} (hne : a ≠ b) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e)
    {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {O : ℕ → Set (ℝ × ℝ)}
    {F : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) (F n) (O n)
      (v n))
    {C : ℝ} (hC : 0 < C)
    (hgood : ∀ n, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), IsTamedAt Δ.metric C (v n) z ∧
      ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points (v n w)).Nodup)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hwin : ∀ᶠ n in atTop, closedBall z δ₀ ⊆ O n) {q : ℝ} (hq : 0 < q)
    (hconc : ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal q ≤ squareIntegral (e ∘ v n) z r) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ m, Δ.MeetsNear (D.w m) (fun n => v (σ n)) z := by
  obtain ⟨σ, hσ, m, hm⟩ := exists_subseq_eventually_of_forall
    (π := fun m => {P : Set D.Surface // IsOpen P ∧
      (connectedComponentIn (⋃ c, familySet D.curve c)ᶜ (D.w m) ∩ P).Nonempty} ×
      {δ : ℝ // 0 < δ})
    (Q := fun m p n => ∃ y ∈ closedBall z p.2.1 ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      ∃ x ∈ p.1.1, x ∈ SymmetricProductSpace.points (v n y)) fun f => by
    obtain ⟨δ, hδf, hδ⟩ := ((eventually_all.2 fun m =>
      Iio_mem_nhds (f m).2.2).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    refine (Δ.eventually_exists_meets_of_concentration hne he hv hC hgood hz hδ₀ hwin hq hconc
      (fun m => (f m).1.2.1) (fun m => (f m).1.2.2) hδ).mono fun n ⟨m, y, hy, h⟩ =>
        ⟨m, y, ⟨closedBall_subset_closedBall (hδf m).le hy.1, hy.2⟩, h⟩
  exact ⟨σ, hσ, m, fun P hPo hP δ hδ => hm (⟨P, hPo, hP⟩, ⟨δ, hδ⟩)⟩

/-- Meeting near a point passes to subsequences. -/
theorem MeetsNear.comp_tendsto {w₀ : D.Surface}
    {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {z : ℝ × ℝ}
    (h : Δ.MeetsNear w₀ v z) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    Δ.MeetsNear w₀ (fun n => v (σ n)) z :=
  fun P hPo hP δ hδ => hσ.eventually (h P hPo hP δ hδ)

/-- **Labels at finitely many points.**  If along every subsequence each of finitely many points
meets, along a further one, the region of one of the points of `S`, then one subsequence does so
at all of them. -/
theorem exists_subseq_forall_meetsNear {ι : Type*} [Finite ι] {S : Set D.Surface}
    {h : ι → ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {B : ι → Set (ℝ × ℝ)}
    (hB : ∀ i, (B i).Finite)
    (hlab : ∀ i, ∀ z ∈ B i, ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∃ w ∈ S, Δ.MeetsNear w (fun n => h i (σ (τ n))) z) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, ∀ z ∈ B i, ∃ w ∈ S, Δ.MeetsNear w (fun n => h i (σ n)) z := by
  have hA : {iz : ι × (ℝ × ℝ) | iz.2 ∈ B iz.1}.Finite :=
    (finite_univ.prod (finite_iUnion hB)).subset fun iz hiz =>
      ⟨mem_univ _, mem_iUnion.2 ⟨iz.1, hiz⟩⟩
  suffices hmain : ∀ A : Set (ι × (ℝ × ℝ)), A.Finite → A ⊆ {iz | iz.2 ∈ B iz.1} →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ iz ∈ A, ∃ w ∈ S, Δ.MeetsNear w (fun n => h iz.1 (σ n)) iz.2 by
    obtain ⟨σ, hσ, hmeet⟩ := hmain _ hA subset_rfl
    exact ⟨σ, hσ, fun i z hz => hmeet (i, z) hz⟩
  intro A hA'
  induction A, hA' using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨id, strictMono_id, by simp⟩
  | @insert iz A _ _ ih =>
    intro hsub
    obtain ⟨hiz, hA''⟩ := insert_subset_iff.1 hsub
    obtain ⟨σ, hσ, hmeet⟩ := ih hA''
    obtain ⟨τ, hτ, hw⟩ := hlab iz.1 iz.2 hiz σ hσ
    refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
    rintro jz (rfl | hjz)
    · exact hw
    · obtain ⟨w, hwS, hjw⟩ := hmeet jz hjz
      exact ⟨w, hwS, MeetsNear.comp_tendsto Δ hjw hτ.tendsto_atTop⟩

end MultiAnalyticData

end FloerAnalysis
