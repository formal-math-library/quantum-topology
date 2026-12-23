/-
The curve found by sweeping a cabling annulus between the discs of two levels.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Small.AnnulusPosition
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Cabling
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.CoreCircle
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.SideLoops
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Sweep
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Bounded
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.AnnulusSweep.RimPush

/-!
# The curve on a level above a knot

A knot on a regular level misses an essential disc below it and has, in each thin neighbourhood,
the rims of a cabling annulus. A little higher the rim of the disc gives an essential loop null
below, on a top level some essential loop is null above, and the annulus is pulled off both by
isotopies away from the knot and put in position for the sweep. So its inner rim goes by an
isotopy onto a curve of a level between them that is a power of a primitive loop on both sides,
the exponent above being at least two.

## Main results

* `Manifold3.SeifertIsotopy.exists_curve_above_knot`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The image of the round annulus by a thickening has no interior. -/
theorem interior_image_sweepAnnulus {M : Type*} [TopologicalSpace M] {a : ℂ × ℝ → M}
    (ha : IsOpenEmbedding fun p : {p : ℂ × ℝ | p.1 ≠ 0} => a p) :
    interior ((fun w => a (w, 0)) '' sweepAnnulus) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨w, hw, rfl⟩ := interior_subset hx
  have hw0 : w ≠ 0 := fun e => hw.2 (e ▸ mem_ball_self one_pos)
  have hcont : Continuous fun r : ℝ => a (w, r) :=
    ha.continuous.comp (Continuous.subtype_mk (f := fun r : ℝ => (w, r)) (by fun_prop) fun _ => hw0)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hcont) 0 hx
  have hmem : ε / 2 ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨v, hv, e⟩ := interior_subset (hsub hmem)
  have hv0 : v ≠ 0 := fun e' => hv.2 (e' ▸ mem_ball_self one_pos)
  have := congrArg Subtype.val (ha.injective (a₁ := ⟨(v, 0), hv0⟩) (a₂ := ⟨(w, ε / 2), hw0⟩) e)
  linarith [congrArg Prod.snd this]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Off the rim of a disc above.** A loop of a regular level, null above it in an open set and
not in the level, gives such an embedded loop off which closed sets without interior are moved in
the open set over a slightly lower level. -/
theorem exists_loop_isotopy_off_above {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {W : Set M} (hW : IsOpen W) {t η : ℝ} (hη : 0 < η)
    (hreg : ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hsides : {x | t ≤ h x} ⊆ W) (γ : C(Circle, {x | h x = t})) (hγ : ¬γ.Nullhomotopic)
    (hnull : IsNullIn {x | t ≤ h x} γ) :
    ∃ δ : C(Circle, {x | h x = t}), Injective δ ∧ ¬δ.Nullhomotopic ∧
      IsNullIn {x | t ≤ h x} δ ∧ ∀ A : Set M, IsClosed A → interior A = ∅ →
        ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
          (∀ x, x ∉ W ∨ h x ≤ t - η → k x = x) ∧
          Disjoint (k '' A) (range fun ζ => (δ ζ : M)) := by
  have e : ∀ x, -h x = -t ↔ h x = t := fun x => neg_inj
  let to' : C({x | h x = t}, {x | -h x = -t}) := ⟨fun x => ⟨x, (e x).2 x.2⟩, by fun_prop⟩
  let from' : C({x | -h x = -t}, {x | h x = t}) := ⟨fun x => ⟨x, (e x).1 x.2⟩, by fun_prop⟩
  have hreg' : ∀ x ∈ W, -h x = -t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -h y) x ≠ 0 :=
    fun x _ hx h0 => hreg x ((e x).1 hx) (by
      rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -h y) x = -mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x from
        (((hh x).mdifferentiableAt (by simp)).hasMFDerivAt.neg).mfderiv] at h0
      exact neg_eq_zero.1 h0)
  obtain ⟨δ, hδi, -, hδn, hδnull, hoff⟩ := exists_loop_isotopy_off (h := fun y => -h y) hh.neg hW
    hη hreg' (to'.comp γ) (fun ζ => hsides (γ ζ).2.ge)
    (fun hn => hγ (by
      have := hn.comp_right from'
      rwa [show from'.comp (to'.comp γ) = γ from ContinuousMap.ext fun ζ => Subtype.ext rfl]
        at this))
    (fun τ hτ => by
      let v : C({x | t ≤ h x}, ↥(W ∩ {x | -h x ≤ -t})) :=
        ⟨fun x => ⟨x, hsides x.2, neg_le_neg x.2.out⟩, by fun_prop⟩
      have := (hnull ⟨fun ζ => ⟨γ ζ, (γ ζ).2.ge⟩, by fun_prop⟩ fun ζ => rfl).comp_right v
      convert this using 1
      exact ContinuousMap.ext fun ζ => Subtype.ext (hτ ζ))
  refine ⟨from'.comp δ, fun x y hxy => hδi (Subtype.ext (congrArg Subtype.val hxy :)),
    fun hn => hδn ?_, fun τ hτ => ?_, fun A hA hAi => ?_⟩
  · have := hn.comp_right to'
    rwa [show to'.comp (from'.comp δ) = δ from ContinuousMap.ext fun ζ => Subtype.ext rfl] at this
  · let v : C(↥(W ∩ {x | -h x ≤ -t}), {x | t ≤ h x}) :=
      ⟨fun x => ⟨x, neg_le_neg_iff.1 x.2.2.out⟩, by fun_prop⟩
    have hle : ∀ x : {x | -h x = -t}, (x : M) ∈ W ∩ {x | -h x ≤ -t} := fun x =>
      ⟨hsides ((e x).1 x.2).ge, (x.2.out).le⟩
    have := (hδnull ⟨fun ζ => ⟨δ ζ, hle _⟩, by fun_prop⟩ fun ζ => rfl).comp_right v
    convert this using 1
    exact ContinuousMap.ext fun ζ => Subtype.ext (hτ ζ)
  · obtain ⟨k, hk, ⟨C, -, hC, hkC⟩, hdis⟩ := hoff A hA hAi
    refine ⟨k, hk, fun x hx => hkC fun hxC => ?_, hdis⟩
    rcases hx with hx | hx
    · exact hx (hC hxC).1
    · linarith [(hC hxC).2.out]

/-- **The curve.** The inner rim of some cabling annulus goes by an isotopy onto a curve of a
level above the knot that is a power of a primitive loop on both sides, with exponent at least
two above. -/
theorem exists_curve_above_knot {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {s t₁ : ℝ}
    (hst : s < t₁) (hreg : ∀ x, h x ∈ Icc s t₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hsides : GenusTwoSides h t₁) {K : Set M} (hK : IsClosed K) (hKs : ∀ x ∈ K, h x = s)
    {D : Set M} (hD : IsEssentialDiscRel (h ⁻¹' {s}) D) (hDs : D ⊆ h ⁻¹' Iic s)
    (hDK : Disjoint D K) {U : ℝ → Set M} (hUo : ∀ r, 0 < r → IsOpen (U r))
    (hUs : ∀ O, IsOpen O → K ⊆ O → ∃ r₁ > 0, ∀ r ∈ Ioo (0 : ℝ) r₁, U r ⊆ O)
    {P : Set M → Prop} {n : ℕ} {cl : Circle → M}
    (hann : ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ A : ℂ × ℝ → M, IsCablingAnnulus K (U r) A ∧
      P ((fun w => A (w, 0)) '' sphere 0 1) ∧ ∃ σ τ : C(Circle, U r),
        (∀ ζ, (σ ζ : M) = A ((ζ : ℂ), 0)) ∧ (∀ ζ, (τ ζ : M) = cl (ζ ^ n)) ∧ σ.Homotopic τ)
    (hsplit : ∀ u₀ ∈ Ioo s t₁, ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∀ u ∈ Icc u₀ t₁,
      IsPrimitivePowerIn {x | h x ≤ u} cl 1 ∧ ∀ A : ℂ × ℝ → M, IsCablingAnnulus K (U r) A →
        (∃ D : SplitGroups {x | h x = u} ({x | h x ≤ u} \ K) {x | u ≤ h x}
            (fun ζ => A ((ζ : ℂ), 0)),
          ∃ e : FundamentalGroup {x | u ≤ h x} ⟨D.base, D.base.2.ge⟩ ≃* FreeGroup (Fin 2),
            D.fF = e.toMonoidHom.comp (FundamentalGroup.map
              (ContinuousMap.inclusion (fun y (hy : h y = u) => hy.ge)) D.base)) ∧
          IsNotSpanned ({x | h x ≤ u} \ K) fun w => A (w, 0)) :
    ∃ (Φ : M ≃ₜ M) (R : Set M), Homeomorph.IsotopicThrough ⊤ Φ 1 ∧ P R ∧
      ∃ u ∈ Ioc s t₁, ∃ γ : C(Circle, {x | h x = u}), Injective γ ∧
        (range fun ζ => (γ ζ : M)) = Φ '' R ∧
        IsPrimitivePowerIn {x | h x ≤ u} (fun ζ => γ ζ) n ∧
        ∃ k : ℤ, 2 ≤ k.natAbs ∧ IsPrimitivePowerIn {x | u ≤ h x} (fun ζ => γ ζ) k := by
  obtain ⟨Θ, δ₀, hΘ, -, -⟩ :=
    Thin.exists_isBandFlow hh fun x hx => hreg x (hx ▸ left_mem_Icc.2 hst.le)
  have hδ₀ := hΘ.pos
  obtain ⟨t₀, ht₀s, ht₀δ, ht₀₁⟩ : ∃ t₀, s < t₀ ∧ t₀ ≤ s + δ₀ ∧ t₀ < t₁ :=
    ⟨s + min δ₀ (t₁ - s) / 2, by linarith [lt_min hδ₀ (sub_pos.2 hst)],
      by linarith [min_le_left δ₀ (t₁ - s), lt_min hδ₀ (sub_pos.2 hst)],
      by linarith [min_le_right δ₀ (t₁ - s), lt_min hδ₀ (sub_pos.2 hst)]⟩
  have hI₀ : t₀ ∈ Icc s t₁ := ⟨ht₀s.le, ht₀₁.le⟩
  obtain ⟨d₀, hd₀n, hd₀null⟩ :=
    exists_null_below_higher hΘ hD hDs hKs hDK ⟨ht₀s.le, ht₀δ⟩
  obtain ⟨m₀, hm₀n, hm₀null⟩ := hsides.exists_null_hi
  -- a neighbourhood of the knot away from the null homotopy and the levels above
  obtain ⟨g, hg⟩ := (Circle.nullhomotopic_iff_exists_extension_closedBall _).1
    (hd₀null ⟨fun ζ => ⟨d₀ ζ, fun hK' => ht₀s.ne ((hKs _ hK').symm.trans (d₀ ζ).2.out),
      le_of_eq (d₀ ζ).2.out⟩, by fun_prop⟩ fun ζ => rfl)
  let T : Set M := range (fun z => (g z : M)) ∪ {x | t₀ ≤ h x}
  have hT : IsClosed T := (isCompact_range (continuous_subtype_val.comp g.continuous)).isClosed.union
    (isClosed_le continuous_const hh.continuous)
  have hKT : K ⊆ Tᶜ := by
    rintro x hx (⟨z, rfl⟩ | hx')
    · exact (g z).2.1 hx
    · linarith [hKs x hx, hx'.out]
  obtain ⟨O, hO, hKO, hOT⟩ := normal_exists_closure_subset hK hT.isOpen_compl hKT
  let W : Set M := (closure O)ᶜ
  have hWo : IsOpen W := isClosed_closure.isOpen_compl
  have hTW : T ⊆ W := fun x hx hx' => hOT hx' hx
  have hη : (0 : ℝ) < (t₁ - t₀) / 2 := by linarith
  obtain ⟨d, hdi, -, hdn, hdnull, hdoff⟩ := exists_loop_isotopy_off hh hWo hη
    (fun x _ hx => hreg x (hx ▸ hI₀)) d₀ (fun ζ => hTW (Or.inr (d₀ ζ).2.out.ge)) hd₀n
    (fun τ hτ => (Circle.nullhomotopic_iff_exists_extension_closedBall _).2
      ⟨⟨fun z => ⟨g z, hTW (Or.inl ⟨z, rfl⟩), (g z).2.2⟩, by fun_prop⟩, fun ζ =>
        Subtype.ext ((congrArg Subtype.val (hg ζ)).trans (hτ ζ).symm)⟩)
  obtain ⟨m, hmi, hmn, hmnull, hmoff⟩ := exists_loop_isotopy_off_above hh hWo hη
    (fun x hx => hreg x (hx ▸ right_mem_Icc.2 hst.le))
    (fun x hx => hTW (Or.inr (ht₀₁.le.trans hx))) m₀ hm₀n hm₀null
  have hOlow : ∀ x ∈ O, h x < t₀ := fun x hx =>
    lt_of_not_ge fun h' => hOT (subset_closure hx) (Or.inr h')
  -- the annulus
  obtain ⟨r₁, hr₁, hUO⟩ := hUs O hO hKO
  obtain ⟨r₂, hr₂, hann⟩ := hann
  obtain ⟨r₃, hr₃, hsplit⟩ := hsplit t₀ ⟨ht₀s, ht₀₁⟩
  set r := min r₁ (min r₂ r₃) / 2
  have hr : 0 < r := half_pos (lt_min hr₁ (lt_min hr₂ hr₃))
  have hUrO : U r ⊆ O := hUO r ⟨hr, (half_lt_self (lt_min hr₁ (lt_min hr₂ hr₃))).trans_le
    (min_le_left _ _)⟩
  have hrr : r < min r₂ r₃ :=
    (half_lt_self (lt_min hr₁ (lt_min hr₂ hr₃))).trans_le (min_le_right _ _)
  obtain ⟨A₀, hA₀, hPA, σ, τ, hσ, hτ, hστ⟩ := hann r ⟨hr, hrr.trans_le (min_le_left _ _)⟩
  replace hsplit := hsplit r ⟨hr, hrr.trans_le (min_le_right _ _)⟩
  have hAc : IsCompact sweepAnnulus := (isCompact_closedBall _ _).diff isOpen_ball
  have hne : ∀ z ∈ sweepAnnulus, z ≠ (0 : ℂ) := fun z hz e =>
    hz.2 (e ▸ mem_ball_self one_pos)
  have hclosed : ∀ {A : ℂ × ℝ → M}, IsCablingAnnulus K (U r) A →
      IsClosed ((fun w => A (w, 0)) '' sweepAnnulus) := fun {A} hA => by
    refine (hAc.image_of_continuousOn ?_).isClosed
    exact continuousOn_iff_continuous_domRestrict.2 (hA.isOpenEmbedding.continuous.comp
      (Continuous.subtype_mk (f := fun z : sweepAnnulus => ((z : ℂ), (0 : ℝ))) (by fun_prop)
        fun z => hne z z.2))
  have hmove : ∀ {A : ℂ × ℝ → M} {k : M ≃ₜ M}, IsCablingAnnulus K (U r) A →
      (∀ x ∈ closure O, k x = x) → IsCablingAnnulus K (U r) (k ∘ A) := fun {A k} hA hk => by
    have himage : ∀ S ⊆ O, k '' S = S := fun S hS =>
      (image_congr fun x hx => hk x (subset_closure (hS hx))).trans (image_id' S)
    have := hA.map k
    rwa [himage K hKO, himage _ hUrO] at this
  obtain ⟨km, hkm, hkmfix, hkmdis⟩ :=
    hmoff _ (hclosed hA₀) (interior_image_sweepAnnulus hA₀.isOpenEmbedding)
  have hA₁ := hmove hA₀ fun x hx => hkmfix x (Or.inl fun h' => h' hx)
  obtain ⟨kd, hkd, ⟨C, -, hC, hkdC⟩, hkddis⟩ :=
    hdoff _ (hclosed hA₁) (interior_image_sweepAnnulus hA₁.isOpenEmbedding)
  have hA₂ := hmove hA₁ fun x hx => hkdC fun hxC => (hC hxC).1 hx
  set A₂ : ℂ × ℝ → M := kd ∘ (km ∘ A₀)
  set Kp : Set M := K ∪ ((range fun ζ => (d ζ : M)) ∪ range fun ζ => (m ζ : M))
  have hKp : IsClosed Kp := hK.union
    ((isCompact_range (continuous_subtype_val.comp d.continuous)).isClosed.union
      (isCompact_range (continuous_subtype_val.comp m.continuous)).isClosed)
  have hA₂Kp : ∀ z ∈ sweepAnnulus, A₂ (z, 0) ∉ Kp := by
    rintro z hz (hK' | hd' | ⟨ζ, hm'⟩)
    · exact hA₂.notMem (z, 0) (hne z hz) hK'
    · exact hkddis.le_bot ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hd'⟩
    · have hfix : kd (m ζ : M) = m ζ := hkdC fun hxC => by
        have h1 : h (m ζ : M) < t₀ + (t₁ - t₀) / 2 := (hC hxC).2
        linarith [(m ζ).2.out]
      exact hkmdis.le_bot ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩,
        ⟨ζ, kd.injective (hfix.trans (hm' : (m ζ : M) = A₂ (z, 0)))⟩⟩
  have hrimsA₂ : ∀ z ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2, A₂ (z, 0) ∈ U r \ K := fun z hz =>
    ⟨hA₂.mem_rims z hz, hA₂.notMem (z, 0) fun e => by
      rcases hz with hz | hz <;> rw [show z = 0 from e] at hz <;> simp at hz⟩
  obtain ⟨a, V, G, hV, hAV, ha, hinj, hr₀', hr₁', hcross, hG, hG0, hG1, hGK, hGL, k, hk, hka⟩ :=
    exists_crossing_position hh (e := A₂) (O := ⟨{p : ℂ × ℝ | p.1 ≠ 0},
      isOpen_ne.preimage continuous_fst⟩) hA₂.isOpenEmbedding
      (fun p hp => hne p.1 hp.1) hKp hA₂Kp ((hUo r hr).sdiff hK) ht₀₁.le hrimsA₂
      fun x hx => hreg x ⟨ht₀s.le.trans hx.1, hx.2⟩
  have hA₃ : IsCablingAnnulus K (U r) (k ∘ A₂) :=
    hA₂.of_homotopy k (fun x hx => apply_of_isIsotopicToIdRel hk (Or.inl hx)) hG hG0
      (fun z => (hG1 z).trans (hka z).symm) (fun q z hz h' => hGK q z hz (Or.inl h'))
      fun q z hz => (hGL q z hz).1
  have hfun : (fun w => (k ∘ A₂) (w, 0)) = a := funext hka
  have hrim : (fun ζ : Circle => (k ∘ A₂) ((ζ : ℂ), 0)) = fun ζ : Circle => a ζ :=
    funext fun ζ => hka _
  have haKp : ∀ z ∈ sweepAnnulus, a z ∉ Kp := fun z hz => hG1 z ▸ hGK 1 z hz
  have harims : ∀ z ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2, a z ∈ U r := fun z hz =>
    hG1 z ▸ (hGL 1 z hz).1
  obtain ⟨u, hu, δ, Φ, γ, b, hδi, hδin, -, hΦ, hγΦ, hγi, -, -, -, -, hhom, hpow⟩ :=
    exists_loop_homotopic_rim_off_null hh hV hAV ha hinj hK (fun z hz h' => haKp z hz (Or.inl h'))
      ht₀₁ (fun x hx => (hKs x hx).trans_lt ht₀s) (fun z hz => hOlow _ (hUrO (harims z hz)))
      (fun x hx => hreg x ⟨ht₀s.le.trans hx.1, hx.2⟩) hcross
      (fun u hu => by
        obtain ⟨D', -⟩ := ((hsplit u hu).2 _ hA₃).1
        exact ⟨hrim ▸ D'⟩)
      hr₀' hr₁' hdi hdn
      (fun τ hτ => by
        let v : C(↥(W ∩ {x | h x ≤ t₀}), ↥({x | h x ≤ t₀} \ K)) :=
          ⟨fun x => ⟨x, x.2.2, fun h' => x.2.1 (subset_closure (hKO h'))⟩, by fun_prop⟩
        have := (hdnull ⟨fun ζ => ⟨d ζ, hTW (Or.inr (d ζ).2.out.ge), le_of_eq (d ζ).2.out⟩,
          by fun_prop⟩ fun ζ => rfl).comp_right v
        convert this using 1
        exact ContinuousMap.ext fun ζ => Subtype.ext (hτ ζ))
      (fun ζ ⟨z, hz, e⟩ => haKp z hz (Or.inr (Or.inl ⟨ζ, e.symm⟩)))
      hmi hmn hmnull (fun ζ ⟨z, hz, e⟩ => haKp z hz (Or.inr (Or.inr ⟨ζ, e.symm⟩)))
      (fun u hu => hfun ▸ ((hsplit u hu).2 _ hA₃).2)
  -- the rim is moved onto the curve
  obtain ⟨Ψ, hΨ, hΨr⟩ := exists_isotopy_rim_circle hA₃.isOpenEmbedding
    (J := range δ) ⟨δ, δ.continuous, hδi, rfl⟩ hδin
  have hkiso := isotopicThrough_of_isIsotopicToIdRel hk
  refine ⟨Φ * (Ψ * (k * (kd * km))), _, hΦ.mul_one (hΨ.mul_one (hkiso.mul_one (hkd.mul_one hkm))),
    hPA, u, ⟨ht₀s.trans_le hu.1, hu.2⟩, γ, hγi, ?_, ?_, ?_⟩
  · have hmove' : (fun w => (k ∘ A₂) (w, 0)) '' sphere 0 1 =
        (fun x => (k * (kd * km)) x) '' ((fun w => A₀ (w, 0)) '' sphere 0 1) := by
      rw [image_image]
      rfl
    rw [show ((Φ * (Ψ * (k * (kd * km))) : M ≃ₜ M) : M → M) =
      fun x => Φ (Ψ ((k * (kd * km)) x)) from rfl, ← image_image (fun x => Φ x), ← image_image Ψ,
      ← hmove', hΨr, hfun, image_image, ← range_comp]
    exact congrArg range (funext fun ζ => hγΦ ζ)
  · -- below: a power of the core
    have hsub : U r ⊆ {x | h x ≤ u} := fun x hx => (hOlow x (hUrO hx)).le.trans hu.1
    let ι : C(↥(U r), {x | h x ≤ u}) := ContinuousMap.inclusion hsub
    obtain ⟨ρ₀, ρ₁, hρ₀, hρ₁, hρ⟩ := hhom
    let ι' : C(↥({x | h x ≤ u} \ K), {x | h x ≤ u}) := ContinuousMap.inclusion sdiff_subset
    have hcirc : ∀ ζ : Circle, (ζ : ℂ) ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2 := fun ζ =>
      Or.inl (mem_sphere_zero_iff_norm.2 (Circle.norm_coe ζ))
    have hfix : ∀ ζ : Circle, A₂ ((ζ : ℂ), 0) = A₀ ((ζ : ℂ), 0) := fun ζ => by
      have hx : A₀ ((ζ : ℂ), 0) ∈ closure O :=
        subset_closure (hUrO (hA₀.mem_rims _ (hcirc ζ)))
      show kd (km _) = _
      rw [hkmfix _ (Or.inl fun h' => h' hx)]
      exact hkdC fun hxC => (hC hxC).1 hx
    have h01 : (ι.comp σ).Homotopic (ι'.comp ρ₀) := by
      have hz : ∀ ζ : Circle, (ζ : ℂ) ∈ sweepAnnulus := fun ζ => by simp [Circle.norm_coe]
      refine ⟨⟨⟨fun x => ⟨G ((x.1 : ℝ), (x.2 : ℂ)), hsub (hGL _ _ (hcirc x.2)).1⟩,
        (hG.comp_continuous (by fun_prop) fun x => ⟨mem_univ _, hz x.2⟩).subtype_mk _⟩,
        fun ζ => Subtype.ext ?_, fun ζ => Subtype.ext ?_⟩⟩
      · exact (hG0 _).trans ((hfix ζ).trans (hσ ζ).symm)
      · exact (hG1 _).trans (hρ₀ ζ).symm
    have hcl := ((hsplit u hu).1).pow n
    rw [one_mul] at hcl
    exact hcl.of_homotopic (ρ := ι.comp τ) (ρ' := ι'.comp ρ₁) (fun ζ => hτ ζ) hρ₁
      (((ContinuousMap.Homotopic.refl ι).comp hστ.symm).trans
        (h01.trans ((ContinuousMap.Homotopic.refl ι').comp hρ)))
  · -- above: a proper power
    obtain ⟨⟨D', e, he⟩, -⟩ := (hsplit u hu).2 _ hA₃
    have key : ∀ {rim : Circle → M}, rim = (fun ζ : Circle => (k ∘ A₂) ((ζ : ℂ), 0)) →
        ∃ D'' : SplitGroups {x | h x = u} ({x | h x ≤ u} \ K) {x | u ≤ h x} rim,
        ∃ e : FundamentalGroup {x | u ≤ h x} ⟨D''.base, D''.base.2.ge⟩ ≃* FreeGroup (Fin 2),
          D''.fF = e.toMonoidHom.comp (FundamentalGroup.map
            (ContinuousMap.inclusion (fun y (hy : h y = u) => hy.ge)) D''.base) := by
      rintro rim rfl
      exact ⟨D', e, he⟩
    obtain ⟨D'', e'', he''⟩ := key hrim.symm
    obtain ⟨g', hg', φ, i, q, v, hq, hval⟩ := hpow D''
    rw [he''] at hval
    exact ⟨q, hq, isPrimitivePowerIn_of_representsLoop (fun ζ => rfl) e'' (hg'.map _) hval⟩

end Manifold3.SeifertIsotopy

end
