/-
Two discs in lenses on the two sides of a pair of common points have opposite signs.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateSystems
import Canon.Lemmas.FloerApplications.Signs.Lens.DiagonalFrames
import Canon.Lemmas.FloerApplications.Signs.Lens.EdgeSpeeds
import Canon.Lemmas.FloerApplications.Signs.Lens.LensGauge
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Degree
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Ends
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Velocity

/-!
# Signs of discs in opposite lenses

Two circles that meet in two points bound two lenses there.  The discs in the two lenses from one
point to the other have their edges in opposite directions, so that their signs are opposite for
coordinate systems of orientations.

## Main results

* `FarFloer.Signs.eq_neg_of_lenses`: the signs.
-/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FarFloer.Signs

section Frames

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {v : ℝ × ℝ → Fin d → ℂ}

/-- The frames with full turns added to the angles. -/
def addTurns (F : FramedTori (d := d) Tα Tβ) (n : X → Fin d → ℤ) : FramedTori (d := d) Tα Tβ :=
  { F with
    angle := fun q j => F.angle q j + n q j * (2 * π)
    isGeneric := fun q hq j m h => F.isGeneric q hq j (m - 2 * n q j) (by
      push_cast
      linear_combination h)
    rotation := fun q hq w => (F.rotation q hq w).trans (congrArg _ (funext fun j => by
      have h : Complex.exp (((F.angle q j + n q j * (2 * π) : ℝ) : ℂ) * Complex.I * (1 : ℝ)) =
          Complex.exp ((F.angle q j : ℂ) * Complex.I * (1 : ℝ)) := by
        rw [← mul_one (Complex.exp ((F.angle q j : ℂ) * Complex.I * (1 : ℝ))),
          ← Complex.exp_int_mul_two_pi_mul_I (n q j), ← Complex.exp_add]
        congr 1
        push_cast
        ring
      exact congrArg (· * w j) h.symm)) }

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The equations of a border read in a gauge are positive on the section read there. -/
theorem pos_changeBorder {f : StripBorder d} {w : ℝ × ℝ → Fin d → ℂ} (hw : fieldMul G w = v)
    (h : CoherentOrientation.IsPositiveOn f v) (j) :
    0 < (changeBorder G (fun p => Ring.inverse (G p)) f).Q w j := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  subst hw
  exact h j

/-- The velocity of a strip in a gauge is a solution with the velocity of the edge as its values
there. -/
theorem exists_gauge_velocity [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    (hI : IsTamedPath Tα Tβ (complexPath d X)) (hF : F.ExtendsLocally) (hr : r.IsOver φ)
    (hG : IsGauge F r x y k G) (hv : v ∈ stripSections d)
    (hvel : r.IsTranslationVelocity (complexPath d X) v) :
    ∃ w ∈ stripSections d, fieldMul G w = v ∧ modelOperator (gaugePotential r G) w = 0 ∧
      ∀ t, HasDerivAt (fun s => chartAt (Fin d → ℂ) (r.map (0, t)) (r.map (0, s)))
        (F.frameβ (r.map (0, t)) (w (0, t))) t := by
  obtain ⟨w, hw, rfl⟩ := (hG.change hr).bijOn_back.surjOn hv
  refine ⟨w, hw, rfl, ?_, fun t => ?_⟩
  · rw [(hG.intertwines hI hF hr).eq w hw, hvel.2, map_zero]
  have hint : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), strip ∈ 𝓝 p := fun p hp =>
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hself : ∀ p ∈ strip, r.frame p (SeidelSmith.stripVelocity r p) = fderivWithin ℝ
      (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) strip p (0, 1) := fun p hp => by
    have h := SeidelSmith.frameInChart_stripVelocity hr hp (mem_extChartAt_source (r.map p))
    rw [frameInChart_eq, chartDeriv_self] at h
    exact h
  have heq : EqOn ((hG.change hr).back w) (SeidelSmith.stripVelocity r) strip :=
    EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (fun p hp => by
      have h1 := hvel.1 p hp
      have hp' := mem_of_mem_nhds (hint p hp)
      rw [← fderivWithin_of_mem_nhds (hint p hp), ← hself p hp'] at h1
      have h2 := fun v => DFunLike.congr_fun (hr.2.1 p hp').2 v
      exact (h2 _).symm.trans ((congrArg (r.coframe p) h1).trans (h2 _)))
      hv.1.2.1.continuousOn (SeidelSmith.contDiffOn_stripVelocity hr).continuousOn
      (prod_mono Ioo_subset_Icc_self Subset.rfl) strip_subset_closure_interior
  have h0 : ((0, t) : ℝ × ℝ) ∈ strip := ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  have h := SeidelSmith.hasDerivAt_chart_map hr (left_mem_Icc.2 zero_le_one)
    (mem_extChartAt_source (r.map (0, t)))
  rw [← hself _ h0, ← heq h0] at h
  exact (hG.edge_zero t (w (0, t))) ▸ h

end Frames

section Lens

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Circle → S} {i : Fin d} {C C' : Fin d → Set S} {x y : SymmetricProductSpace S d}
  {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
  {r : StripRep d (SymmetricProductSpace S d)}
  {F : FramedTori (d := d) (torus (range ∘ a)) (torus (range ∘ b))}
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {f : StripBorder d}
  {v : ℝ × ℝ → Fin d → ℂ}

/-- **The velocity of a disc in a lens** in a diagonal gauge. -/
theorem IsLensBox.exists_gauge_velocity (h : IsLensBox a b i C) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b)
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hI : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b))
      (complexPath d (SymmetricProductSpace S d))) (hF : F.ExtendsLocally)
    {μ ν : Fin d → Circle → ℝ} (hα : ∀ σ, (∀ k, a k (σ k) ∈ C k) → ∀ v,
      F.frameα (SymmetricProductSpace.mk fun k => a k (σ k)) v =
        torusVector SymmetricProductSpace.mk a σ fun k => μ k (σ k) * v k)
    (hβ : ∀ σ, (∀ k, b k (σ k) ∈ C k) → ∀ v,
      F.frameβ (SymmetricProductSpace.mk fun k => b k (σ k)) v =
        torusVector SymmetricProductSpace.mk b σ fun k => ν k (σ k) * v k)
    (hangle : ∀ j, j ≠ i → F.angle y j = F.angle x j)
    (hindex : ∑ k, ⌊F.angle y k / π⌋ - ∑ k, ⌊F.angle x k / π⌋ = 1) (hr : r.IsOver φ)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexPath d (SymmetricProductSpace S d)) u)
    (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p))
    (hlin : r.IsLinearization (complexPath d (SymmetricProductSpace S d)))
    (hC : ∀ p ∈ strip, r.map p ∈ boxSet C) (hx : x ∈ boxSet C) (hy : y ∈ boxSet C)
    (hm : f.m = 0) (hn : f.n = 1)
    (hf : f.IsFraming (r.operator (complexPath d (SymmetricProductSpace S d))) (stripSections d)
      (stripTargets d) (stripForms d)) (hv : v ∈ stripSections d)
    (hvel : r.IsTranslationVelocity (complexPath d (SymmetricProductSpace S d)) v) :
    ∃ G w, IsGauge F r x y 0 G ∧ IsDiagonal (gaugePotential r G) ∧ w ∈ stripSections d ∧
      fieldMul G w = v ∧ modelOperator (gaugePotential r G) w = 0 ∧
      HasAngularSpeed (fun t => torusParam b (r.map (0, t)) i)
        (fun t => ν i (torusParam b (r.map (0, t)) i) * (w (0, t) i).re) ∧
      Tendsto (fun t => torusParam b (r.map (0, t)) i) atBot (𝓝 (torusParam b x i)) ∧
      Tendsto (fun t => torusParam b (r.map (0, t)) i) atTop (𝓝 (torusParam b y i)) ∧
      ∀ t, b i (torusParam b (r.map (0, t)) i) ∈ C i := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d) := IsManifold.real_of_complex _
  have : NeZero d := ⟨i.pos.ne'⟩
  obtain ⟨k, G₀, hG₀, -⟩ := exists_gauge hF hr
  obtain rfl : k = 0 := by
    obtain ⟨ha', hb'⟩ := isGeneric_ends (F := F) hr k
    have h1 := IsModelFraming.index_eq ha' hb' (hG₀.isPotential hr) (hG₀.isModelFraming hI hF hr hf)
    rw [(changeBorder_level G₀ _ f).1, (changeBorder_level G₀ _ f).2, hm, hn,
      sum_floor_shiftEnd] at h1
    push_cast at h1
    omega
  obtain ⟨G, hG, hGd⟩ := h.exists_isDiagonal_gauge ha hb hI hr hu hmap hlin hC hx hy hα hβ hangle
    hG₀
  obtain ⟨w, hw, hwv, hw0, hder⟩ := FarFloer.Signs.exists_gauge_velocity hI hF hr hG hv hvel
  have h0 : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ strip := fun t => ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  have hmem : ∀ t, r.map (0, t) ∈ torus (range ∘ b) := fun t => (map_edge_mem hr t).2
  have hin : ∀ t k, b k (torusParam b (r.map (0, t)) k) ∈ C k := fun t =>
    apply_torusParam_mem hb h.subset_upper (hmem t) (hC _ (h0 t))
  have hlim : ∀ {z : SymmetricProductSpace S d} {σ : ℤˣ}, z ∈ torus (range ∘ b) → r.HasEnd z σ →
      Tendsto (fun t => torusParam b (r.map (0, ((σ : ℤ) : ℝ) * t)) i) atTop
        (𝓝 (torusParam b z i)) := fun {z σ} hz he => by
    obtain ⟨R, l, hR, -, hm', -⟩ := exists_rep_end hr he
    have h1 := (SeidelSmith.StripIndex.tendsto_map (left_mem_Icc.2 zero_le_one) hm' ⟨R, hR⟩).1
    refine tendsto_pi_nhds.1 ((isClosedEmbedding_torusParam hb).isInducing.tendsto_nhds_iff.2 ?_) i
    simp only [comp_def, mk_torusParam hb hz]
    exact h1.congr fun t => (mk_torusParam hb (hmem _)).symm
  obtain ⟨hxT, hyT⟩ := mem_inter_of_isOver hr
  refine ⟨G, w, hG, hGd, hw, hwv, hw0, ?_, ?_, ?_, fun t => hin t i⟩
  · have h2 := hasAngularSpeed_torusParam hb hbs (γ := fun t => r.map (0, t))
      (v := fun t k => ν k (torusParam b (r.map (0, t)) k) * w (0, t) k)
      ((continuousOn_map hr).comp_continuous (by fun_prop) h0) hmem (fun t => ?_) i
    · simpa using h2
    · have h1 := hβ (torusParam b (r.map (0, t))) (hin t) (w (0, t))
      rw [mk_torusParam hb (hmem t)] at h1
      exact h1 ▸ hder t
  · have h1 := (hlim hxT.2 hr.2.2.2.2.2.1).comp tendsto_neg_atBot_atTop
    simpa [comp_def] using h1
  · simpa using hlim hyT.2 hr.2.2.2.2.2.2

variable {T T' : Set (SymmetricProductSpace S d)} {x y : ↥(T ∩ T')}
  {φ φ' : WhitneyClass T T' (x : SymmetricProductSpace S d) y}
  {O O' : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **Discs in opposite lenses have opposite signs** in every system that differs from all
coordinate systems by signs at the ends. -/
theorem eq_neg_of_lenses (h : IsLensBox a b i C) (h' : IsLensBox a b i C') (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hT : torus (range ∘ a) = T) (hT' : torus (range ∘ b) = T')
    (hxy : torusParam b x i ≠ torusParam b y i) (hx : (x : SymmetricProductSpace S d) ∈ boxSet C)
    (hy : (y : SymmetricProductSpace S d) ∈ boxSet C)
    (hx' : (x : SymmetricProductSpace S d) ∈ boxSet C')
    (hy' : (y : SymmetricProductSpace S d) ∈ boxSet C')
    (hCC : ∀ s, b i s ∈ C i → b i s ∈ C' i → s = torusParam b x i ∨ s = torusParam b y i)
    {o : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
        IsTamedPath T T' J} T T'}
    (ho : ∀ o₀, IsCoordinateSystem o₀ → ∃ ε : ℤˣ, HasSignRatio o₀ o φ ε ∧ HasSignRatio o₀ o φ' ε)
    {ε ε' : ℤ} (hO : o.HasDiskSign (complexPath d (SymmetricProductSpace S d)) φ O ε)
    (hO' : o.HasDiskSign (complexPath d (SymmetricProductSpace S d)) φ' O' ε')
    (hOC : ∀ u ∈ O, ∀ z, u z ∈ boxSet C) (hOC' : ∀ u ∈ O', ∀ z, u z ∈ boxSet C') : ε' = -ε := by
  subst hT hT'
  classical
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d) := IsManifold.real_of_complex _
  -- the fixed points
  have hst : ∀ k, k ≠ i → a k (torusParam a x k) = b k (torusParam b x k) := fun k hk =>
    h.subsingleton k hk (apply_torusParam_mem ha h.subset_lower x.2.1 hx k)
      (apply_torusParam_mem hb h.subset_upper x.2.2 hx k)
  have hfix : ∀ {c : Fin d → Circle → S} {B : Fin d → Set S}, IsCurveFamily c →
      (∀ k, k ≠ i → B k ⊆ range (c k)) → (∀ k, k ≠ i → (B k).Subsingleton) →
      (x : SymmetricProductSpace S d) ∈ torus (range ∘ c) →
      (x : SymmetricProductSpace S d) ∈ boxSet B → ∀ σ : Fin d → Circle, (∀ k, c k (σ k) ∈ B k) →
        ∀ k, k ≠ i → σ k = torusParam c x k := fun hc hB hs hxT hxB σ hσ k hk =>
    hc.injective k (hs k hk (hσ k) (apply_torusParam_mem hc hB hxT hxB k))
  obtain ⟨F₁, hF₁, hcα, hcβ, ⟨μ, hα⟩, hβ, hφ⟩ := exists_diagonalFrames ha hb hab has hbs hst
  obtain ⟨sgn, hsys, hins⟩ := exists_isSignSystem_insertion d
  obtain ⟨hI, hOm, u, hu, r, f, hr, hmap, hlin, hm, hn, hf, ⟨v, hv, hvel, hpos⟩, rfl⟩ := hO
  obtain ⟨-, hOm', u', hu', r', f', hr', hmap', hlin', hm', hn', hf', ⟨v', hv', hvel', hpos'⟩,
    rfl⟩ := hO'
  have hol : ∀ {ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S d) y} {Q}, Q ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ)
        (complexPath d (SymmetricProductSpace S d)) (torus (range ∘ a)) (torus (range ∘ b)) x y ψ →
      ∀ w ∈ Q, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexPath d (SymmetricProductSpace S d)) w := by
    rintro ψ _ ⟨w₀, hw₀, rfl⟩ w hw
    obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hw
    exact (translate_mem_moduliSpace hw₀ τ).2.2.2
  have hext : ∀ {B : Fin d → Set S} {Q : Set C(Metric.closedBall (0 : ℂ) 1,
      SymmetricProductSpace S d)}, (∀ u ∈ Q, ∀ z, u z ∈ boxSet B) → ∀ u ∈ Q, ∀ z,
        diskExtension u z ∈ boxSet B := fun hQ u hu z => by
    rw [diskExtension]
    split_ifs
    exacts [hQ u hu _, hQ u hu _]
  -- frames for which the shift of the angles is zero
  obtain ⟨k, hk⟩ := index_eq_sum_floor hI hF₁ hr.1 hf
  rw [hm, hn] at hk
  have hne : (x : SymmetricProductSpace S d) ≠ y := fun he => hxy (by rw [he])
  set F := addTurns F₁ fun q j => if q = y ∧ j = i then k else 0 with hF
  have hax : ∀ j, F.angle x j = F₁.angle x j := fun j => by simp [hF, addTurns, hne]
  have hay : ∀ j, F.angle y j = F₁.angle y j + (if j = i then k else 0 : ℤ) * (2 * π) := fun j => by
    simp [hF, addTurns]
  have hFe : F.ExtendsLocally := hF₁
  have hpt : ∀ z ∈ torus (range ∘ a) ∩ torus (range ∘ b), z ∈ boxSet C → ∀ j, F₁.angle z j =
      Complex.arg (velocity (a j) (torusParam a z j) / velocity (b j) (torusParam b z j)) := by
    intro z hz hzC j
    have h0 := hfix ha h.subset_lower h.subsingleton x.2.1 hx _
      (apply_torusParam_mem ha h.subset_lower hz.1 hzC)
    have h1 := hφ _ (torusParam b z) h0 (apply_eq_of_mk_eq hb hst
      ((mk_torusParam ha hz.1).trans (mk_torusParam hb hz.2).symm) h0).1 j
    rwa [mk_torusParam ha hz.1] at h1
  have hangle : ∀ j, j ≠ i → F.angle y j = F.angle x j := fun j hj => by
    rw [hax, hay, if_neg hj, hpt x x.2 hx, hpt y y.2 hy,
      torusParam_eq_of_subsingleton ha h.subset_lower (h.subsingleton j hj) y.2.1 hy x.2.1 hx,
      torusParam_eq_of_subsingleton hb h.subset_upper (h.subsingleton j hj) y.2.2 hy x.2.2 hx]
    simp
  have hindex : ∑ j, ⌊F.angle y j / π⌋ - ∑ j, ⌊F.angle x j / π⌋ = 1 := by
    have h1 : ∀ j, ⌊F.angle y j / π⌋ = ⌊F₁.angle y j / π⌋ + if j = i then 2 * k else 0 := by
      intro j
      rw [hay, ← Int.floor_add_intCast]
      congr 1
      split_ifs
      · push_cast
        field_simp
      · simp
    simp only [hax, h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    push_cast at hk
    linarith
  obtain ⟨ε, hε, hε'⟩ := ho _ (isCoordinateSystem_orientationOfSigns hsys hins hFe hcα hcβ)
  have hβ' : ∀ σ, (∀ k, k ≠ i → σ k = torusParam b x k) → ∀ v,
      F.frameβ (SymmetricProductSpace.mk fun k => b k (σ k)) v =
        torusVector SymmetricProductSpace.mk b σ fun k => (1 : ℝ) * v k := fun σ hσ v =>
    (hβ σ hσ v).trans (by simp)
  obtain ⟨G, w, hG, hGd, hw, hwv, hw0, hsp, hbot, htop, hin⟩ := h.exists_gauge_velocity ha hb hbs hI
    hFe (ν := fun _ _ => 1) (fun σ hσ => hα σ (hfix ha h.subset_lower h.subsingleton x.2.1 hx σ hσ))
    (fun σ hσ => hβ' σ (hfix hb h.subset_upper h.subsingleton x.2.2 hx σ hσ)) hangle hindex hr.1
    (hol hOm u hu) hmap hlin (fun p hp => hmap p hp ▸ hext hOC u hu _) hx hy hm hn hf hv hvel
  obtain ⟨G', w', hG', hGd', hw', hwv', hw0', hsp', hbot', htop', hin'⟩ := h'.exists_gauge_velocity
    ha hb hbs hI hFe (ν := fun _ _ => 1)
    (fun σ hσ => hα σ (hfix ha h'.subset_lower h'.subsingleton x.2.1 hx' σ hσ))
    (fun σ hσ => hβ' σ (hfix hb h'.subset_upper h'.subsingleton x.2.2 hx' σ hσ)) hangle hindex hr'.1
    (hol hOm' u' hu') hmap' hlin' (fun p hp => hmap' p hp ▸ hext hOC' u' hu' _) hx' hy' hm' hn' hf'
    hv' hvel'
  simp only [one_mul] at hsp hsp'
  rw [hε _ r hI hr.1 f hf, hε' _ r' hI hr'.1 f' hf', ← mul_neg]
  congr 1
  show orientationSign sgn F x y _ r' f' = -orientationSign sgn F x y _ r f
  rw [orientationSign_complexPath hI hFe hr.1 hsys.isModelSign hG hf,
    orientationSign_complexPath hI hFe hr'.1 hsys.isModelSign hG' hf', gaugeSign, gaugeSign]
  obtain ⟨hgx, hgy⟩ := isGeneric_ends (F := F) hr.1 0
  have hs := hsys.isModelSign _ _ hgx hgy
  have hP := hG.isPotential hr.1
  have hP' := hG'.isPotential hr'.1
  have hfr := hG.isModelFraming hI hFe hr.1 hf
  have hfr' := hG'.isModelFraming hI hFe hr'.1 hf'
  have hl := changeBorder_level G (fun p => Ring.inverse (G p)) f
  have hl' := changeBorder_level G' (fun p => Ring.inverse (G' p)) f'
  have hq := pos_changeBorder hwv hpos
  have hq' := pos_changeBorder hwv' hpos'
  have key := fun {t t' : ℝ} => sign_mul_eq_of_isDiagonal hs hgx hgy hP hP' hGd hGd' hfr hfr'
    (hl.1.trans hm) (hl.2.trans hn) (hl'.1.trans hm') (hl'.2.trans hn') hw hw' hw0 hw0' hq hq'
    (i := i) (t := t) (t' := t')
  -- the edges of the two discs run in opposite directions
  obtain ⟨t, t', ht, ht'⟩ | ⟨t, t', ht, ht'⟩ := exists_opposite_speeds hxy hsp hsp' hbot htop hbot'
    htop' fun t t' he => hCC _ (hin t) (he ▸ hin' t')
  · simpa [sign_pos ht, sign_neg ht', neg_eq_iff_eq_neg] using key ht.ne' ht'.ne
  · simpa [sign_neg ht, sign_pos ht'] using key ht.ne ht'.ne'

end Lens

end FarFloer.Signs

end
