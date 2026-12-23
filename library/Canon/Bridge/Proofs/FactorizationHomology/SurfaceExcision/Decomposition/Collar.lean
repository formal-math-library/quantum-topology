/-
A manifold with a finite cover by half-space charts is homeomorphic to itself with a collar
attached.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Collar.Push
import Canon.Other.Proofs.Lemmas.Manifold.Open.CollarExtension
import Mathlib.Topology.PartitionOfUnity

/-!
# A global collar from finitely many global charts

Let finitely many charts of a manifold with boundary have the whole half-space as target and
cover the boundary. Each of them lifts the manifold inside its extension by an open collar by a
height that is supported in the chart, compactly or not, so their sum, a partition of unity,
lifts it to height one along the whole boundary. This is Connelly's proof of the collaring
theorem of Brown, without compactness.

## Main results

* `FactorizationHomology.Collaring.exists_push`: the elementary step.
* `FactorizationHomology.Collaring.exists_homeomorph_below_one`: the manifold is homeomorphic
  to itself with a collar of height one, by a map that sends the boundary to the top.
-/

noncomputable section

open Set Filter Topology Function Metric Canon Canon.OpenCollarExtension

namespace FactorizationHomology.Collaring

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- The slide is continuous in its five arguments, the end points included. -/
theorem continuous_slide {X : Type*} [TopologicalSpace X] {R A P Q T : X → ℝ} (hR : Continuous R)
    (hA : Continuous A) (hP : Continuous P) (hQ : Continuous Q) (hT : Continuous T)
    (hp : ∀ x, P x ∈ Ioo (R x) (A x)) :
    Continuous fun x => slide (R x) (A x) (P x) (Q x) (T x) := by
  have h1 : Continuous fun x => (T x - R x) / (P x - R x) :=
    (hT.sub hR).div (hP.sub hR) fun x => (sub_pos.2 (hp x).1).ne'
  have h2 : Continuous fun x => (A x - T x) / (A x - P x) :=
    (hA.sub hT).div (hA.sub hP) fun x => (sub_pos.2 (hp x).2).ne'
  unfold slide
  fun_prop

/-- A boundary point is sent to the bounding hyperplane, whose points are fixed by the
projection. -/
theorem flat_of_apply_zero {v : EuclideanSpace ℝ (Fin n)} (h : v 0 = 0) : (flat n v).1 = v := by
  simp [flat, h]

/-- **The elementary push along a global chart.** A height supported in a chart whose target is
the whole half-space is added to a height by a homeomorphism of the extension. -/
theorem exists_push [NormalSpace M] (h : IsTopologicalManifoldWithBoundary n M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) (he : e.target = univ) (σ τ : C(M, ℝ))
    (hσ0 : ∀ x, 0 ≤ σ x) (hτ0 : ∀ x, 0 ≤ τ x) (hτe : tsupport τ ⊆ e.source) :
    ∃ Ψ : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M,
      (∀ z, z.1.1 ∈ Canon.manifoldBoundary n M → z.1.2 = σ z.1.1 →
          (Ψ z).1 = (z.1.1, σ z.1.1 + τ z.1.1)) ∧
        ∀ z, Ψ z ∈ below n (fun x => σ x + τ x) ↔ z ∈ below n σ := by
  classical
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨Homeomorph.refl _, fun z => (hM.false z.1.1).elim, fun z => (hM.false z.1.1).elim⟩
  set u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have hu : u 0 = 1 := by simp [u]
  set c := chart h e (incl n M x₀)
  have hct : c.target = univ := by
    change clamp n ⁻¹' e.target = univ
    rw [he, preimage_univ]
  have hsymm : Continuous e.symm := continuousOn_univ.1 (he ▸ e.continuousOn_symm)
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun v => σ (e.symm (flat n v))
  let T : EuclideanSpace ℝ (Fin n) → ℝ := fun v => τ (e.symm (flat n v))
  have hSc : Continuous S := σ.continuous.comp (hsymm.comp (flat n).continuous)
  have hTc : Continuous T := τ.continuous.comp (hsymm.comp (flat n).continuous)
  have hS0 : ∀ v, 0 ≤ S v := fun v => hσ0 _
  have hT0 : ∀ v, 0 ≤ T v := fun v => hτ0 _
  -- a depth below which nothing moves, inside a neighbourhood of the support
  obtain ⟨V, hVo, hKV, hVe⟩ :=
    normal_exists_closure_subset (isClosed_tsupport τ) e.open_source hτe
  set K : Set (EuclideanSpace ℝ (Fin n)) := (fun v => e.symm (flat n v)) ⁻¹' tsupport τ
  set O : Set (EuclideanSpace ℝ (Fin n)) :=
    ((fun p => e.symm (clamp n p)) ⁻¹' V ∪ Kᶜ) ∩ {p | p 0 < 1}
  have hO : IsOpen O := ((hVo.preimage (hsymm.comp (clamp n).continuous)).union
    ((isClosed_tsupport τ).preimage (hsymm.comp (flat n).continuous)).isOpen_compl).inter
      (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) 0) continuous_const)
  have hne : Oᶜ.Nonempty := ⟨u, fun hu' => by simpa [hu] using hu'.2⟩
  have hflat0 : ∀ v, (flat n v).1 0 = 0 := fun v => by simp [flat]
  have hflatO : ∀ v, (flat n v).1 ∈ O := fun v => by
    refine ⟨?_, by simp [hflat0]⟩
    by_cases hv : (flat n v).1 ∈ K
    · refine Or.inl ?_
      have hK : clamp n (flat n v).1 = flat n (flat n v).1 := Subtype.ext (by
        rw [flat_of_apply_zero (hflat0 v)]
        simp [clamp, depth, hflat0])
      change e.symm (clamp n (flat n v).1) ∈ V
      rw [hK]
      exact hKV hv
    · exact Or.inr hv
  let a : EuclideanSpace ℝ (Fin n) → ℝ := fun v => infDist (flat n v).1 Oᶜ
  have hac : Continuous a :=
    (continuous_infDist_pt _).comp (continuous_subtype_val.comp (flat n).continuous)
  have ha : ∀ v, 0 < a v := fun v =>
    (hO.isClosed_compl.notMem_iff_infDist_pos hne).1 fun hv => hv (hflatO v)
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun v => -(S v + T v + 1)
  -- the slide of the coordinates
  let P : EuclideanSpace ℝ (Fin n) → ℝ := fun v => -S v
  let Q : EuclideanSpace ℝ (Fin n) → ℝ := fun v => -(S v + T v)
  have hP : ∀ v, P v ∈ Ioo (r v) (a v) := fun v =>
    ⟨by simp only [P, r]; linarith [hT0 v], by simp only [P]; linarith [hS0 v, ha v]⟩
  have hQ : ∀ v, Q v ∈ Ioo (r v) (a v) := fun v =>
    ⟨by simp only [Q, r]; linarith, by simp only [Q]; linarith [hS0 v, hT0 v, ha v]⟩
  let g : (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p q v => v + (slide (r v) (a v) (p v) (q v) (v 0) - v 0) • u
  have hg0 : ∀ p q v, g p q v 0 = slide (r v) (a v) (p v) (q v) (v 0) := fun p q v => by
    simp [g, hu]
  have hgflat : ∀ p q v, flat n (g p q v) = flat n v := fun p q v => flat_add_smul v _
  have hgc : ∀ p q : EuclideanSpace ℝ (Fin n) → ℝ, Continuous p → Continuous q →
      (∀ v, p v ∈ Ioo (r v) (a v)) → Continuous (g p q) := fun p q hp hq hpm =>
    continuous_id.add (((continuous_slide (hSc.add hTc |>.add continuous_const).neg hac hp hq
      (PiLp.continuous_apply 2 _ 0) hpm).sub (PiLp.continuous_apply 2 _ 0)).smul continuous_const)
  have hinv : ∀ p q : EuclideanSpace ℝ (Fin n) → ℝ, (∀ v, p v ∈ Ioo (r v) (a v)) →
      (∀ v, q v ∈ Ioo (r v) (a v)) → (∀ w v, flat n w = flat n v → p w = p v ∧ q w = q v) →
      ∀ v, g q p (g p q v) = v := by
    intro p q hp hq hpq v
    obtain ⟨e₁, e₂⟩ := hpq _ _ (hgflat p q v)
    have e₃ : r (g p q v) = r v := by simp only [r, S, T, hgflat]
    have e₄ : a (g p q v) = a v := by simp only [a, hgflat]
    change g p q v + (slide (r (g p q v)) (a (g p q v)) (q (g p q v)) (p (g p q v))
      (g p q v 0) - g p q v 0) • u = v
    rw [e₁, e₂, e₃, e₄, hg0, slide_slide (hp v) (hq v)]
    simp [g, add_assoc, ← add_smul]
  have hPQ : ∀ w v, flat n w = flat n v → P w = P v ∧ Q w = Q v := fun w v hwv => by
    simp [P, Q, S, T, hwv]
  let G : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    ⟨⟨g P Q, g Q P, hinv P Q hP hQ hPQ, hinv Q P hQ hP fun w v hwv => (hPQ w v hwv).symm⟩,
      hgc P Q hSc.neg (hSc.add hTc).neg hP, hgc Q P (hSc.add hTc).neg hSc.neg hQ⟩
  -- nothing moves off the closed set over the closure of the neighbourhood
  have hmove : ∀ v, G v ≠ v → e.symm (clamp n v) ∈ closure V := fun v hv => by
    have hTv : T v ≠ 0 := fun h0 => hv (by
      change g P Q v = v
      simp [g, P, Q, h0, slide_self])
    have hv0 : v 0 < a v := not_le.1 fun hle => hv (by
      change g P Q v = v
      simp [g, slide_of_notMem (hP v) (Or.inr hle)])
    set p := (clamp n v).1
    have hpv : p = (flat n v).1 + max (v 0) 0 • u := by
      have : max (v 0) 0 = v 0 + depth v := by
        unfold depth
        rcases le_total (v 0) 0 with h0 | h0 <;> simp [h0]
      change v + depth v • u = v - v 0 • u + _ • u
      rw [this]
      module
    have hdist : dist p (flat n v).1 < a v := by
      rw [dist_eq_norm, hpv, add_sub_cancel_left, norm_smul]
      simp [u, abs_of_nonneg (le_max_right (v 0) 0), hv0, ha v]
    have hpO : p ∈ O := by
      by_contra hp
      exact absurd (infDist_le_dist_of_mem (x := (flat n v).1) hp) (not_le.2
        (by rw [dist_comm]; exact hdist))
    have hflatp : flat n p = flat n v := by
      rw [hpv, flat_add_smul]
      exact Subtype.ext (flat_of_apply_zero (hflat0 v))
    have hclamp : clamp n p = clamp n v := Subtype.ext (by
      have : depth p = 0 := max_eq_right (neg_nonpos.2 (clamp n v).2)
      change p + depth p • u = p
      rw [this, zero_smul, add_zero])
    rcases hpO.1 with hpV | hpK
    · change e.symm (clamp n p) ∈ V at hpV
      rw [hclamp] at hpV
      exact subset_closure hpV
    · refine absurd ?_ hpK
      change e.symm (flat n p) ∈ tsupport τ
      rw [hflatp]
      exact subset_tsupport τ hTv
  have hmove' : ∀ v, G.symm v ≠ v → e.symm (clamp n v) ∈ closure V := fun v hv => by
    have hne' : G (G.symm v) ≠ G.symm v := by
      rw [G.apply_symm_apply]
      exact hv.symm
    by_contra hnot
    have h1 := hmove _ hne'
    have hT' : G v = v := not_not.1 fun hv' => hnot (hmove v hv')
    exact hv (G.symm_apply_eq.2 hT'.symm)
  let ext' : (EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) →
      OpenCollarExtension n M → OpenCollarExtension n M :=
    fun F z => if z ∈ c.source then c.symm (F (c z)) else z
  have hcont : ∀ F : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      (∀ v, F v ≠ v → e.symm (clamp n v) ∈ closure V) → Continuous (ext' F) := fun F hF => by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ c.source
    · have hcs : ContinuousAt c.symm (F (c z)) :=
        c.continuousAt_symm (hct ▸ mem_univ _)
      have hFc : ContinuousAt (fun w => F (c w)) z :=
        F.continuous.continuousAt.comp' (c.continuousAt hz)
      exact (hcs.comp (f := fun w => F (c w)) hFc).congr
        (eventually_of_mem (c.open_source.mem_nhds hz) fun w hw => (if_pos hw).symm)
    · have hclosed : IsClosed {w : OpenCollarExtension n M | w.1.1 ∈ closure V} :=
        isClosed_closure.preimage (continuous_fst.comp continuous_subtype_val)
      refine continuousAt_id.congr (eventually_of_mem (hclosed.isOpen_compl.mem_nhds
        (x := z) fun hzV => hz (hVe hzV)) fun w hw => ?_)
      change w = ext' F w
      by_cases hws : w ∈ c.source
      · simp only [ext', if_pos hws]
        have hclamp : clamp n (c w) = e w.1.1 := clamp_sub_smul e w hws
        have : F (c w) = c w := not_not.1 fun hne' => hw (show w.1.1 ∈ closure V by
          have := hF _ hne'
          rwa [hclamp, e.left_inv hws] at this)
        rw [this, c.left_inv hws]
      · simp [ext', hws]
  have hext : ∀ (F : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) z,
      ext' F.symm (ext' F z) = z := fun F z => by
    by_cases hz : z ∈ c.source
    · have hz' : c.symm (F (c z)) ∈ c.source := c.map_target (hct ▸ mem_univ _)
      simp only [ext', if_pos hz, if_pos hz']
      rw [c.right_inv (hct ▸ mem_univ _), F.symm_apply_apply, c.left_inv hz]
    · simp [ext', hz]
  let Ψ : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M :=
    { toFun := ext' G
      invFun := ext' G.symm
      left_inv := hext G
      right_inv := fun z => by simpa using hext G.symm z
      continuous_toFun := hcont G hmove
      continuous_invFun := hcont G.symm hmove' }
  have hin : ∀ {z}, z ∈ c.source → Ψ z ∈ c.source ∧ c (Ψ z) = g P Q (c z) := fun {z} hz => by
    change ext' G z ∈ c.source ∧ c (ext' G z) = _
    simp only [ext', if_pos hz]
    exact ⟨c.map_target (hct ▸ mem_univ _), c.right_inv (hct ▸ mem_univ _)⟩
  have hbelow : ∀ (f : M → ℝ), (∀ x, 0 ≤ f x) → ∀ {z}, z ∈ c.source →
      (z ∈ below n f ↔ -f (e.symm (flat n (c z))) ≤ c z 0) := fun f hf {z} hz => by
    rw [mem_below_iff h e (incl n M x₀) hf hz]
    have hval : edgeValue e f (c z) = f (e.symm (flat n (c z))) := by
      simp [edgeValue, he]
    rw [hval]
    constructor
    · rintro (h0 | h0) <;> linarith [hf (e.symm (flat n (c z)))]
    · intro h0
      exact Or.inr (by linarith)
  refine ⟨Ψ, fun z hb ht => ?_, fun z => ?_⟩
  · by_cases hz : z ∈ c.source
    · have hz0 : (e z.1.1).val 0 = 0 := chart_apply_zero e hz hb
      have hflat : flat n (c z) = e z.1.1 :=
        Subtype.ext (by simp [flat, c, chart, hz0])
      have hcz0 : c z 0 = -σ z.1.1 := by simp [c, chart, hz0, ht]
      have hSz : S (c z) = σ z.1.1 := by simp [S, hflat, e.left_inv hz]
      have hTz : T (c z) = τ z.1.1 := by simp [T, hflat, e.left_inv hz]
      have hmem : σ z.1.1 + τ z.1.1 = 0 ∨
          z.1.1 ∈ Canon.manifoldBoundary n M ∧ 0 ≤ σ z.1.1 + τ z.1.1 :=
        Or.inr ⟨hb, add_nonneg (hσ0 _) (hτ0 _)⟩
      have hval : c (Ψ z) = (e z.1.1).val - (σ z.1.1 + τ z.1.1) • u := by
        rw [(hin hz).2]
        have hp := hP (c z)
        have : slide (r (c z)) (a (c z)) (P (c z)) (Q (c z)) (c z 0) = Q (c z) := by
          rw [show c z 0 = P (c z) by simp [P, hSz, hcz0],
            slide_of_le hp hp.1.le le_rfl, mul_div_cancel_left₀ _ (sub_pos.2 hp.1).ne']
          ring
        change c z + (slide (r (c z)) (a (c z)) (P (c z)) (Q (c z)) (c z 0) - c z 0) • u = _
        rw [this]
        simp only [Q, hSz, hTz, hcz0]
        simp [c, chart, u, ht]
        module
      have : Ψ z = ⟨(z.1.1, σ z.1.1 + τ z.1.1), hmem⟩ :=
        c.injOn (hin hz).1 hz (hval.trans rfl)
      rw [this]
    · have hτz : τ z.1.1 = 0 := image_eq_zero_of_notMem_tsupport fun hx => hz (hτe hx)
      have : Ψ z = z := if_neg hz
      rw [this, hτz, add_zero, ← ht]
  · by_cases hz : z ∈ c.source
    · rw [hbelow _ (fun x => add_nonneg (hσ0 x) (hτ0 x)) (hin hz).1, hbelow σ hσ0 hz, (hin hz).2,
        hgflat, hg0]
      exact le_slide_iff (hP (c z)) (hQ (c z))
    · have hΨ : Ψ z = z := if_neg hz
      rw [hΨ]
      have hτz : τ z.1.1 = 0 := image_eq_zero_of_notMem_tsupport fun hx => hz (hτe hx)
      simp [below, hτz]

/-- **A global collar.** A manifold with boundary in which finitely many charts onto the whole
half-space cover the boundary is homeomorphic to itself with a collar of height one, with the
boundary going to the top. -/
theorem exists_homeomorph_below_one [NormalSpace M] [ParacompactSpace M]
    (h : IsTopologicalManifoldWithBoundary n M) {ι : Type*} [Fintype ι]
    (e : ι → OpenPartialHomeomorph M (EuclideanHalfSpace n)) (he : ∀ i, (e i).target = univ)
    (hcov : Canon.manifoldBoundary n M ⊆ ⋃ i, (e i).source) :
    ∃ Φ : M ≃ₜ below n (fun _ : M => (1 : ℝ)),
      ∀ x, (Φ x).1.1.2 = 1 ↔ x ∈ Canon.manifoldBoundary n M := by
  classical
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate
    Canon.isClosed_manifoldBoundary (fun i => (e i).source) (fun i => (e i).open_source) hcov
  have key : ∀ s : Finset ι,
      ∃ Ψ : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M,
        (∀ x ∈ Canon.manifoldBoundary n M, (Ψ (incl n M x)).1 = (x, ∑ i ∈ s, φ i x)) ∧
          ∀ z, Ψ z ∈ below n (fun x => ∑ i ∈ s, φ i x) ↔ z ∈ range (incl n M) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      exact ⟨Homeomorph.refl _, fun x _ => by simp [incl], fun z => by simp [range_incl]⟩
    | insert i s his ih =>
      obtain ⟨Ψ, hb, hr⟩ := ih
      obtain ⟨Φ, hΦb, hΦr⟩ := exists_push h (e i) (he i) (∑ j ∈ s, φ j) (φ i)
        (fun x => by
          rw [ContinuousMap.sum_apply]
          exact Finset.sum_nonneg fun j _ => φ.nonneg j x)
        (φ.nonneg i) (hφ i)
      refine ⟨Ψ.trans Φ, fun x hx => ?_, fun z => ?_⟩
      · have hx' := hb x hx
        rw [Homeomorph.trans_apply, hΦb _ (by rwa [hx']) (by rw [hx', ContinuousMap.sum_apply]),
          hx', Finset.sum_insert his, ContinuousMap.sum_apply, add_comm]
      · rw [← hr, Homeomorph.trans_apply]
        have hfun : (fun x => ∑ j ∈ insert i s, φ j x) =
            fun x => (∑ j ∈ s, φ j : C(M, ℝ)) x + φ i x := funext fun x => by
          rw [Finset.sum_insert his, ContinuousMap.sum_apply, add_comm]
        rw [hfun, hΦr, ContinuousMap.coe_sum]
        simp [below, Finset.sum_apply]
  obtain ⟨Ψ, hb, hr⟩ := key Finset.univ
  have hone : ∀ x ∈ Canon.manifoldBoundary n M, ∑ i, φ i x = 1 := fun x hx => by
    rw [← finsum_eq_sum_of_fintype]
    exact φ.sum_eq_one hx
  have hbelow : below n (fun x => ∑ i, φ i x) = below n (fun _ : M => (1 : ℝ)) := by
    ext z
    rcases z.2 with h0 | ⟨hz, -⟩
    · exact iff_of_true (h0.trans_le (Finset.sum_nonneg fun i _ => φ.nonneg i _))
        (h0.trans_le zero_le_one)
    · change z.1.2 ≤ ∑ i, φ i z.1.1 ↔ _
      rw [hone _ hz]
      rfl
  have hie : IsEmbedding (incl n M) :=
    IsEmbedding.of_leftInverse (f := fun z : OpenCollarExtension n M => z.1.1) (fun _ => rfl)
      (continuous_fst.comp continuous_subtype_val) (incl n M).continuous
  have himage : range (Ψ ∘ incl n M) = below n (fun _ : M => (1 : ℝ)) := by
    rw [← hbelow, range_comp]
    ext z
    obtain ⟨w, rfl⟩ := Ψ.surjective z
    rw [Ψ.injective.mem_set_image, hr]
  let Φ := (Ψ.isEmbedding.comp hie).toHomeomorph.trans (Homeomorph.setCongr himage)
  refine ⟨Φ, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · by_contra hnot
    have hne : (Φ x).1.1.1 ∈ Canon.manifoldBoundary n M := by
      rcases (Φ x).1.2 with h0 | ⟨hz, -⟩
      · exact absurd (h0.symm.trans hx) zero_ne_one
      · exact hz
    have heq : Ψ (incl n M (Φ x).1.1.1) = Ψ (incl n M x) :=
      Subtype.ext ((hb _ hne).trans (Prod.ext rfl ((hone _ hne).trans hx.symm)))
    exact hnot ((hie.injective (Ψ.injective heq)) ▸ hne)
  · change (Ψ (incl n M x)).1.2 = 1
    rw [hb x hx]
    exact hone x hx

end FactorizationHomology.Collaring
