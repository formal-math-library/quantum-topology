/-
Primitives of forms with given periods in the punctured tube of a collar.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.AngularStep
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarSides
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarTube
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.SlitPotentials

/-!
# Forms with periods in the punctured tube

In a collar with a family of connections flat on a slab, closed forms with given periods on the
slab less the puncture are, in the punctured tube over the disc, covariant derivatives up to the
angular form times the parallel function through the period round the puncture.

## Main definitions

* `FarTopology.InstantonClosed.Casson.slit`: the two slit planes.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_periodFormsPrimitive`: the forms and
  the primitive.
-/

open InstantonFloer.Closed Set Filter Metric Topology
open scoped Manifold ContDiff Quaternion Topology unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The plane without the axis on the side opposite to `s`, the origin included. -/
def slit (s : ℝ) : Set E2 :=
  {v | 0 < s * v 0 ∨ v 1 ≠ 0}

/-- The slit planes are open. -/
theorem isOpen_slit (s : ℝ) : IsOpen (slit s) := by
  have h : ∀ i : Fin 2, Continuous fun v : E2 => v i := PiLp.continuous_apply 2 _
  exact (isOpen_lt continuous_const (continuous_const.mul (h 0))).union
    (isOpen_ne.preimage (h 1))

/-- The origin is on no slit plane. -/
theorem ne_zero_of_mem_slit {s : ℝ} {v : E2} (hv : v ∈ slit s) : v ≠ 0 := fun h => by
  simp [slit, h] at hv

/-- The slit planes are star shaped about the middles of their axes. -/
theorem starConvex_slit {s : ℝ} (hs : s ≠ 0) :
    StarConvex ℝ (s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (slit s) := by
  intro v hv a b ha hb hab
  rcases eq_or_lt_of_le hb with rfl | hb'
  · obtain rfl : a = 1 := by linarith
    left
    simp
    positivity
  rcases hv with h | h
  · left
    have : 0 ≤ a * (s * s) := mul_nonneg ha (mul_self_nonneg s)
    simp [mul_add]
    nlinarith
  · right
    simp [hb'.ne', h]

/-- A unit vector on the closed half plane about `s` is on the slit plane. -/
theorem mem_slit_of_norm_eq {s : ℝ} (hs : s ≠ 0) {v : E2} (hv : v ≠ 0) (h : 0 ≤ s * v 0) :
    v ∈ slit s := by
  refine (lt_or_eq_of_le h).imp id fun h0 h1 => hv ?_
  have h2 : v 0 = 0 := (mul_eq_zero.1 h0.symm).resolve_left hs
  ext i
  fin_cases i <;> simp [h1, h2]

namespace CollarLayers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'} {g : ℕ}
  (C : CollarLayers o g)

omit [T2Space M] in
/-- The tube is openly embedded. -/
theorem isOpenEmbedding_tube : IsOpenEmbedding (C.heightMap C.disc) :=
  .of_continuous_injective_isOpenMap
    (C.contMDiff_heightMap C.isLocalDiffeomorph_disc.contMDiff).continuous C.injective_tube
    (C.isLocalDiffeomorph_heightMap C.isLocalDiffeomorph_disc).isOpenMap

omit [T2Space M] in
/-- The part of the tube over a star shaped set of the disc is simply connected. -/
theorem isSimplyConnected_tube {l h : ℝ} (hlh : l < h) {D : Set E2} {c : E2} (hc : c ∈ D)
    (hD : StarConvex ℝ c D) : IsSimplyConnected (C.heightMap C.disc '' (Ioo l h ×ˢ D)) := by
  refine C.isOpenEmbedding_tube.isEmbedding.isSimplyConnected_image.2 ?_
  have hm : (l + h) / 2 ∈ Ioo l h := ⟨by linarith, by linarith⟩
  have := (((convex_Ioo l h).starConvex hm).prod hD).contractibleSpace ⟨((l + h) / 2, c), hm, hc⟩
  exact inferInstanceAs (SimplyConnectedSpace ↥(Ioo l h ×ˢ D))

omit [T2Space M] in
/-- The punctured tube is in the punctured heights. -/
theorem tube_subset_punctured {J : Set ℝ} {D : Set E2} (hD : ∀ v ∈ D, v ≠ 0) :
    C.heightMap C.disc '' (J ×ˢ D) ⊆ C.collar '' (({C.disc 0}ᶜ : Set C.surface) ×ˢ J) := by
  rintro _ ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
  exact ⟨(C.disc s.2, s.1), ⟨fun h => hD _ hs₂ (C.injective_disc h), hs₁⟩, rfl⟩

variable [CompactSpace M] {Q : Type*} [TopologicalSpace Q] {l' h' : ℝ} {A : Q → Form M}

/-- **Forms with given periods and their primitive in the punctured tube**: closed near the heights
`Ioo l h` off the disc of radius `r₁`, with the periods on loops there, and in the punctured tube
a covariant derivative plus `-W dP` times the parallel function through the period round the
puncture. -/
theorem exists_periodFormsPrimitive (hA : ∀ q, IsConnection (A q))
    (hAc : ∀ c, Continuous fun p : Q × M => A p.1 c p.2)
    (hflat : ∀ q, ∀ x ∈ C.heights (Ioo l' h'), ∀ c, starCurvature e (A q) c x = 0)
    {τ : Q → PathTransport (↥(C.collar '' (({C.disc 0}ᶜ : Set C.surface) ×ˢ Ioo l' h')))
      (unitary ℍ[ℝ])}
    (hτ : ∀ q, IsFlatTransport e (A q) Subtype.val (τ q))
    {P : Q → ∀ {a b : ↥(C.collar '' (({C.disc 0}ᶜ : Set C.surface) ×ˢ Ioo l' h'))},
      Path a b → ℍ[ℝ]}
    (hre : ∀ q {a b} (r : Path a b), (P q r).re = 0)
    (hPc : ∀ {a b} (r : Path a b), Continuous fun q => P q r)
    (hlaw : ∀ q {a b d} (r : Path a b) (r' : Path b d),
      P q (r.trans r') = transportVector ((τ q).toFun r') (P q r) + P q r')
    (hhom : ∀ q {a b} {r r' : Path a b}, r.Homotopic r' → P q r = P q r')
    (x₀ : ↥(C.collar '' (({C.disc 0}ᶜ : Set C.surface) ×ˢ Ioo l' h')))
    {x₁ : ↥(C.collar '' (({C.disc 0}ᶜ : Set C.surface) ×ˢ Ioo l' h'))} (m : Path x₁ x₁) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo l' h')
    (hm : ∀ t : I, (m t : M) = C.heightMap C.disc
      (t₀, !₂[Real.cos (2 * Real.pi * t), -Real.sin (2 * Real.pi * t)]))
    {k : Q → M → unitary ℍ[ℝ]}
    (hk : ∀ q, IsUnitGauge e (A q) (C.heightMap C.disc '' (Ioo l' h' ×ˢ ball 0 2)) (k q))
    (hkc : ContinuousOn (fun p : Q × M => (k p.1 p.2 : ℍ[ℝ]))
      (univ ×ˢ (C.heightMap C.disc '' (Ioo l' h' ×ˢ ball 0 2))))
    (hk1 : ∀ q, k q x₁ = 1) {l a₁ b₁ h r₁ r₂ r₅ : ℝ} (hl : l' < l) (hla : l ≤ a₁) (hbh : b₁ ≤ h)
    (hh : h < h') (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hr₅ : r₅ < 2) {θ : ℝ → ℝ}
    (hθ : ∀ t ∈ Ioo a₁ b₁, θ =ᶠ[𝓝 t] fun _ => 1) {W Pc : E2 → ℝ}
    (hPt : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (C.tubeFun θ Pc))
    (hW : ∀ v, r₂ < ‖v‖ → ‖v‖ < r₅ → W v = lowerStep v)
    (hP : ∀ v, r₂ < ‖v‖ → ‖v‖ < r₅ → Pc v = angularStep v) :
    ∃ (b : Q → Form M) (G : Q → M → ℍ[ℝ]),
      (∀ q, IsConnection (b q)) ∧ (∀ c, Continuous fun p : Q × M => b p.1 c p.2) ∧
      (∀ c i, Continuous fun p : Q × M => e.deriv i (b p.1 c) p.2) ∧
      (∀ q, ∀ x ∈ C.collar '' ((C.disc '' closedBall 0 r₁)ᶜ ×ˢ Ioo l h), ∀ c,
        starCovCurl e (A q) (b q) c x = 0) ∧
      (∀ q (p : Path x₀ x₀),
        (∀ t, (p t : M) ∈ C.collar '' ((C.disc '' closedBall 0 r₁)ᶜ ×ˢ Ioo l h)) →
        period e (A q) (b q) (p.map continuous_subtype_val) = P q p) ∧
      (∀ q, IsPrimitiveOn e (A q) (fun c x => b q c x + (C.tubeFun θ W x *
          Manifold.frameDeriv e.toFun c (C.tubeFun θ Pc) x) • transportVector (k q x) (P q m))
        (C.heightMap C.disc '' (Ioo a₁ b₁ ×ˢ {v | r₂ < ‖v‖ ∧ ‖v‖ < r₅})) (G q)) ∧
      ContinuousOn (fun p : Q × M => G p.1 p.2)
        (univ ×ˢ (C.heightMap C.disc '' (Ioo a₁ b₁ ×ˢ {v | r₂ < ‖v‖ ∧ ‖v‖ < r₅}))) := by
  set φ := C.heightMap C.disc
  have hemb : IsOpenEmbedding φ := C.isOpenEmbedding_tube
  let U' := C.collar '' (({C.disc 0}ᶜ : Set C.surface) ×ˢ Ioo l' h')
  set T := φ '' (Ioo l' h' ×ˢ ball (0 : E2) 2)
  have hU : IsOpen U' :=
    C.isLocalDiffeomorph.isOpenMap _ (isOpen_compl_singleton.prod isOpen_Ioo)
  have hUflat : ∀ q, ∀ x ∈ U', ∀ c, starCurvature e (A q) c x = 0 := fun q x hx =>
    hflat q x (image_mono (prod_mono_left (subset_univ _)) hx)
  have hT : IsOpen T := hemb.isOpenMap _ (isOpen_Ioo.prod isOpen_ball)
  have hl'h' : l' < h' := ht₀.1.trans ht₀.2
  let N : ℝ → Set M := fun s => φ '' (Ioo l' h' ×ˢ (ball 0 2 ∩ slit s))
  have hNo : ∀ s, IsOpen (N s) := fun s =>
    hemb.isOpenMap _ (isOpen_Ioo.prod (isOpen_ball.inter (isOpen_slit s)))
  have hNU : ∀ s, N s ⊆ U' := fun s =>
    C.tube_subset_punctured fun v hv => ne_zero_of_mem_slit hv.2
  have hNs : ∀ s : ℝ, s = 1 ∨ s = -1 → IsSimplyConnected (N s) := fun s hs => by
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hc : s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ ball (0 : E2) 2 := by
      rcases hs with rfl | rfl <;> simp
    refine C.isSimplyConnected_tube hl'h' ⟨hc, Or.inl ?_⟩
      (((convex_ball _ _).starConvex hc).inter (starConvex_slit hs0))
    rcases hs with rfl | rfl <;> simp
  -- the two halves of the overlap
  let Wh : ℝ → Set M := fun s => φ '' (Ioo l' h' ×ˢ (ball 0 2 ∩ {v : E2 | 0 < s * v 1}))
  have hWh : ∀ s : ℝ, s ≠ 0 → Wh s ⊆ N 1 ∩ N (-1) ∩ T := fun s hs => by
    rintro _ ⟨u, ⟨hu₁, hu₂, hu₃⟩, rfl⟩
    have h1 : u.2 1 ≠ 0 := fun h => by simp [h] at hu₃
    exact ⟨⟨⟨u, ⟨hu₁, hu₂, Or.inr h1⟩, rfl⟩, ⟨u, ⟨hu₁, hu₂, Or.inr h1⟩, rfl⟩⟩,
      ⟨u, ⟨hu₁, hu₂⟩, rfl⟩⟩
  have hWc : ∀ s : ℝ, (φ (t₀, s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈ Wh s) →
      IsPathConnected (Wh s) := fun s hs => by
    refine (Convex.isPathConnected ((convex_Ioo l' h').prod ((convex_ball (0 : E2) 2).inter ?_))
      (Nonempty.of_image ⟨_, hs⟩)).image hemb.continuous
    exact convex_halfSpace_gt ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩ 0
  -- the circle
  let circ : I → E2 := fun t => !₂[Real.cos (2 * Real.pi * t), -Real.sin (2 * Real.pi * t)]
  have hcn : ∀ t, ‖circ t‖ = 1 := fun t => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [circ, Real.cos_sq_add_sin_sq]
  have hcT : ∀ t, circ t ∈ ball (0 : E2) 2 := fun t => by simp [hcn]
  have hmN : ∀ (s : ℝ) (t : I), s ≠ 0 → 0 ≤ s * Real.cos (2 * Real.pi * t) → (m t : M) ∈ N s :=
    fun s t hs h => ⟨(t₀, circ t), ⟨ht₀, hcT t, mem_slit_of_norm_eq hs (fun h0 =>
      one_ne_zero ((hcn t).symm.trans (norm_eq_zero.2 h0))) (by simpa [circ] using h)⟩, (hm t).symm⟩
  let a : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let b : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have hsub : ∀ (u v : I) (s : ℝ) (R : I → Prop), (∀ t ∈ uIcc u v, R t) → s ≠ 0 →
      (∀ t, R t → 0 ≤ s * Real.cos (2 * Real.pi * t)) → ∀ r, (m.subpath u v r : M) ∈ N s :=
    fun u v s R hR hs hcos r => by
      obtain ⟨t, ht, htr⟩ : m.subpath u v r ∈ m '' uIcc u v :=
        m.range_subpath u v ▸ mem_range_self r
      rw [← htr]
      exact hmN s t hs (hcos t (hR t ht))
  have hπ := Real.pi_pos
  have h₀ : ∀ r, (m.subpath 0 a r : M) ∈ N 1 := hsub 0 a 1 (fun t => (t : ℝ) ≤ 1 / 4)
    (fun t ht => by rw [uIcc_of_le (show (0 : I) ≤ a from a.2.1)] at ht; exact ht.2)
    one_ne_zero fun t ht => by
      rw [one_mul]
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [t.2.1], by nlinarith⟩
  have h₁ : ∀ r, (m.subpath a b r : M) ∈ N (-1) :=
    hsub a b (-1) (fun t => 1 / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 / 4)
    (fun t ht => by rw [uIcc_of_le (show a ≤ b from Subtype.mk_le_mk.2 (by norm_num))] at ht;
                    exact ⟨ht.1, ht.2⟩) (by norm_num) fun t ht => by
      rw [neg_one_mul, neg_nonneg]
      refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_ <;> nlinarith
  have h₂ : ∀ r, (m.subpath b 1 r : M) ∈ N 1 := hsub b 1 1 (fun t => 3 / 4 ≤ (t : ℝ))
    (fun t ht => by rw [uIcc_of_le (show b ≤ (1 : I) from b.2.2)] at ht; exact ht.1)
    one_ne_zero fun t ht => by
      rw [one_mul, ← Real.cos_two_pi_sub]
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [t.2.2], by nlinarith⟩
  have hbW : (m b : M) ∈ Wh 1 := by
    refine ⟨(t₀, circ b), ⟨ht₀, hcT b, ?_⟩, (hm b).symm⟩
    have : Real.sin (2 * Real.pi * (3 / 4)) = -1 := by
      rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]
      simp
    simp [circ, b, this]
  have haW : (m a : M) ∈ Wh (-1) := by
    refine ⟨(t₀, circ a), ⟨ht₀, hcT a, ?_⟩, (hm a).symm⟩
    have : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    show 0 < (-1 : ℝ) * -Real.sin (2 * Real.pi * (1 / 4))
    rw [this]
    norm_num
  have hWhne : ∀ s : ℝ, s = 1 ∨ s = -1 →
      φ (t₀, s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈ Wh s := fun s hs => by
    refine ⟨_, ⟨ht₀, ?_, ?_⟩, rfl⟩ <;> rcases hs with rfl | rfl <;> simp
  obtain ⟨ψ, ψ', hψ, hψ', hup, hdown⟩ := exists_slitPotentials hA hU
    (fun c => (hAc c).continuousOn) hUflat hτ hre hPc hlaw hhom hT hk (hNo 1)
    (hNs 1 (Or.inl rfl)) (hNU 1) (hNo (-1)) (hNs (-1) (Or.inr rfl)) (hNU (-1)) m hk1 h₀ h₁ h₂
    (fun t => ⟨(t₀, circ t), ⟨ht₀, hcT t⟩, (hm t).symm⟩)
    (hWc 1 (hWhne 1 (Or.inl rfl))) (hWc (-1) (hWhne (-1) (Or.inr rfl)))
    (hWh 1 one_ne_zero) (hWh (-1) (by norm_num)) hbW haW
  -- the forms
  set S := C.collar '' ((C.disc '' closedBall (0 : E2) r₁)ᶜ ×ˢ Ioo l h)
  have hS : IsOpen S := C.isLocalDiffeomorph.isOpenMap _
    ((((isCompact_closedBall (0 : E2) r₁).image
      C.isLocalDiffeomorph_disc.contMDiff.continuous).isClosed.isOpen_compl).prod isOpen_Ioo)
  have hSU : closure S ⊆ U' := by
    have hc : IsClosed (C.collar '' ((C.disc '' ball (0 : E2) r₁)ᶜ ×ˢ Icc l h)) :=
      (((C.isLocalDiffeomorph_disc.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.prod
        isCompact_Icc).image C.isLocalDiffeomorph.contMDiff.continuous).isClosed
    refine (closure_minimal (image_mono (Set.prod_mono
      (compl_subset_compl.2 (image_mono ball_subset_closedBall)) Ioo_subset_Icc_self)) hc).trans
      (image_mono (Set.prod_mono ?_ (Icc_subset_Ioo hl hh)))
    exact fun p hp h0 => hp ⟨0, mem_ball_self hr₁, (mem_singleton_iff.1 h0).symm⟩
  obtain ⟨H, bb, hb, hbc, hbd, hcl, hper, hprim⟩ := exists_periodForms hA hU
    (fun c => (hAc c).continuousOn) hUflat hτ hre hPc hlaw hhom x₀ hS hSU
  obtain ⟨hψp, hψc⟩ := hprim _ _ hψ
  obtain ⟨hψp', hψc'⟩ := hprim _ _ hψ'
  set D := C.tubeFun θ Pc
  let G : Q → M → ℍ[ℝ] := fun q x => (ψ' q x - H q x) + D x • (ψ q x - ψ' q x)
  set R := φ '' (Ioo a₁ b₁ ×ˢ {v : E2 | r₂ < ‖v‖ ∧ ‖v‖ < r₅})
  have hRo : IsOpen R := hemb.isOpenMap _ (isOpen_Ioo.prod
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)))
  have hRS : R ⊆ S := by
    rintro _ ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
    refine ⟨(C.disc u.2, u.1), ⟨?_, hla.trans_lt hu₁.1, hu₁.2.trans_le hbh⟩, rfl⟩
    rintro ⟨v, hv, he⟩
    have := C.injective_disc he ▸ mem_closedBall_zero_iff.1 hv
    linarith [hu₂.1]
  have hD : ∀ u ∈ Ioo a₁ b₁ ×ˢ {v : E2 | r₂ < ‖v‖ ∧ ‖v‖ < r₅},
      D (φ u) = angularStep u.2 := fun u hu => by
    rw [show D (φ u) = _ from C.tubeFun_apply θ Pc u, (hθ _ hu.1).self_of_nhds, one_mul,
      hP _ hu.2.1 hu.2.2]
  have hDev : ∀ u ∈ Ioo a₁ b₁ ×ˢ {v : E2 | r₂ < ‖v‖ ∧ ‖v‖ < r₅}, ∀ c : ℝ,
      angularStep =ᶠ[𝓝 u.2] (fun _ => c) → D =ᶠ[𝓝 (φ u)] fun _ => c := fun u hu c hc => by
    have h2 : ∀ᶠ w in 𝓝 u, w ∈ Ioo a₁ b₁ ×ˢ {v : E2 | r₂ < ‖v‖ ∧ ‖v‖ < r₅} ∧
        angularStep w.2 = c :=
      Eventually.and ((isOpen_Ioo.prod ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))).mem_nhds hu)
        (continuousAt_snd.eventually hc)
    rw [← hemb.map_nhds_eq u]
    exact eventually_map.2 (h2.mono fun w hw => (hD w hw.1).trans hw.2)
  -- the three kinds of points
  have key : ∀ q, ∀ x ∈ R, (ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (G q) x ∧ (G q x).re = 0 ∧
      ∀ c, covDeriv e (A q) (G q) c x = bb q c x + (C.tubeFun θ W x *
        Manifold.frameDeriv e.toFun c D x) • transportVector (k q x) (P q m)) ∧
      ContinuousAt (fun p : Q × M => G p.1 p.2) (q, x) := by
    intro q x hx
    obtain ⟨u, hu, rfl⟩ := hx
    have hu' : u.1 ∈ Ioo l' h' := ⟨(hl.trans_le hla).trans hu.1.1, hu.1.2.trans (hbh.trans_lt hh)⟩
    have hball : u.2 ∈ ball (0 : E2) 2 := mem_ball_zero_iff.2 (hu.2.2.trans hr₅)
    have hu0 : u.2 ≠ 0 := fun h => by
      have := hu.2.1
      rw [h, norm_zero] at this
      linarith
    have hSx : φ u ∈ S := hRS ⟨u, hu, rfl⟩
    have hGre : ∀ y, (G q y).re = (ψ' q y - H q y).re := fun y => by
      simp [G, hψ.re_eq_zero, hψ'.re_eq_zero]
    have hz0 : ∀ c₀ : ℝ, angularStep =ᶠ[𝓝 u.2] (fun _ => c₀) → ∀ c,
        (C.tubeFun θ W (φ u) * Manifold.frameDeriv e.toFun c D (φ u)) = 0 := fun c₀ h c => by
      refine mul_eq_zero_of_right _ ?_
      rw [Manifold.frameDeriv, (hDev u hu c₀ h).mfderiv_eq, mfderiv_const]
      rfl
    have hone : ∀ {ψ₁ : Q → M → ℍ[ℝ]} {s : ℝ} {V : Set M}, IsOpen V → φ u ∈ V → φ u ∈ N s →
        (∀ q', IsPrimitiveOn e (A q') (bb q') (N s ∩ S) fun z => ψ₁ q' z - H q' z) →
        ContinuousOn (fun p : Q × M => ψ₁ p.1 p.2 - H p.1 p.2) (univ ×ˢ (N s ∩ S)) →
        (∀ q', ∀ y ∈ V, G q' y = ψ₁ q' y - H q' y) →
        (∀ c, (C.tubeFun θ W (φ u) * Manifold.frameDeriv e.toFun c D (φ u)) = 0) →
        (ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (G q) (φ u) ∧ (G q (φ u)).re = 0 ∧
          ∀ c, covDeriv e (A q) (G q) c (φ u) = bb q c (φ u) + (C.tubeFun θ W (φ u) *
            Manifold.frameDeriv e.toFun c D (φ u)) • transportVector (k q (φ u)) (P q m)) ∧
          ContinuousAt (fun p : Q × M => G p.1 p.2) (q, φ u) := by
      intro ψ₁ s V hV hxV hxN hp hc heq hz
      obtain ⟨h1, h2, h3⟩ := hp q _ ⟨hxN, hSx⟩
      have he : G q =ᶠ[𝓝 (φ u)] fun z => ψ₁ q z - H q z :=
        eventually_of_mem (hV.mem_nhds hxV) (heq q)
      refine ⟨⟨h1.congr_of_eventuallyEq he, by rw [he.eq_of_nhds, h2], fun c => ?_⟩, ?_⟩
      · rw [covDeriv_congr_germ he, h3 c, hz c, zero_smul, add_zero]
      · refine (hc.continuousAt ((isOpen_univ.prod ((hNo s).inter hS)).mem_nhds
          ⟨trivial, hxN, hSx⟩)).congr ?_
        filter_upwards [(continuous_snd.tendsto (q, φ u)).eventually (hV.mem_nhds hxV)] with p hp'
        exact (heq p.1 p.2 hp').symm
    rcases lt_trichotomy (u.2 1) 0 with h1 | h1 | h1
    · -- below the axis
      have hV : φ u ∈ Wh (-1) := ⟨u, ⟨hu', hball, by simpa using h1⟩, rfl⟩
      have hWo : IsOpen (Wh (-1)) := hemb.isOpenMap _ (isOpen_Ioo.prod (isOpen_ball.inter
        (isOpen_lt continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))))
      have hxN : φ u ∈ N (-1) := (hWh (-1) (by norm_num) hV).1.2
      have hxT : φ u ∈ T := (hWh (-1) (by norm_num) hV).2
      set η : M → ℍ[ℝ] := fun y => transportVector (k q y) (P q m)
      have hη := isPrimitiveOn_transportVector hT (hk q) (C := P q m) (hre q m) (φ u) hxT
      obtain ⟨p1, p2, p3⟩ := hψp' q _ ⟨hxN, hSx⟩
      have he : G q =ᶠ[𝓝 (φ u)] fun y => (ψ' q y - H q y) + D y • η y :=
        eventually_of_mem (hWo.mem_nhds hV) fun y hy => by simp only [G, η, hdown q y hy]
      have hDd := (hPt (φ u)).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
      refine ⟨⟨(p1.add ((hPt (φ u)).smul hη.1)).congr_of_eventuallyEq he,
        by rw [hGre, p2], fun c => ?_⟩, ?_⟩
      · have hmul : covDeriv e (A q) (fun y => D y • η y) c (φ u) =
            Manifold.frameDeriv e.toFun c D (φ u) • η (φ u) := by
          simpa using covDeriv_sum_smul (A := A q) (Finset.univ : Finset (Fin 1))
            (r := fun _ => D) (D := fun _ => η) (fun _ _ => hDd)
            (fun _ _ => hη.1.mdifferentiableAt (by simp)) c fun _ _ => hη.2.2 c
        rw [covDeriv_congr_germ he,
          show (fun y => (ψ' q y - H q y) + D y • η y) =
            (fun y => ψ' q y - H q y) + fun y => D y • η y from rfl,
          covDeriv_add_apply c (p1.mdifferentiableAt (by simp))
            (show MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => D y • η y) (φ u) from
              hDd.smul (hη.1.mdifferentiableAt (by simp))), p3 c, hmul]
        congr 1
        rw [show C.tubeFun θ W (φ u) = _ from C.tubeFun_apply θ W u, (hθ _ hu.1).self_of_nhds,
          one_mul, hW _ hu.2.1 hu.2.2]
        rcases angularStep_cases hu0 with h | h | h | ⟨-, h⟩
        iterate 2
          · rw [show Manifold.frameDeriv e.toFun c D (φ u) = 0 by
              rw [Manifold.frameDeriv, (hDev u hu _ h).mfderiv_eq, mfderiv_const]; rfl]
            simp
        · linarith
        · rw [h.self_of_nhds, one_mul]
      · have hc1 : ContinuousAt (fun p : Q × M => ψ' p.1 p.2 - H p.1 p.2) (q, φ u) :=
          hψc'.continuousAt ((isOpen_univ.prod ((hNo (-1)).inter hS)).mem_nhds
            ⟨trivial, hxN, hSx⟩)
        have hk' : ContinuousAt (fun p : Q × M => (k p.1 p.2 : ℍ[ℝ])) (q, φ u) :=
          hkc.continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨trivial, hxT⟩)
        refine (hc1.add ((hPt.continuous.comp continuous_snd).continuousAt.smul
          ((hk'.star.mul ((hPc m).comp continuous_fst).continuousAt).mul hk'))).congr ?_
        filter_upwards [(continuous_snd.tendsto (q, φ u)).eventually (hWo.mem_nhds hV)] with p hp
        simp only [G, hdown p.1 p.2 hp]
        rfl
    · -- on the axis
      have hne : u.2 0 ≠ 0 := fun h => hu0 (by ext i; fin_cases i <;> simp [h, h1])
      have hnorm : ‖u.2‖ = |u.2 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h1]
        simp [Real.sqrt_sq_eq_abs]
      rcases lt_or_gt_of_ne hne with h0 | h0
      · have hs : angularStep =ᶠ[𝓝 u.2] fun _ => (0 : ℝ) := angularStep_eventuallyEq_zero
          (by rw [hnorm, abs_of_neg h0]; linarith)
        obtain ⟨V, hVD, hV, hxV⟩ := eventually_nhds_iff.1 (hDev u hu 0 hs)
        exact hone hV hxV ⟨u, ⟨hu', hball, Or.inl (by simpa using h0)⟩, rfl⟩ hψp' hψc'
          (fun q' y hy => by simp [G, hVD y hy]) (hz0 0 hs)
      · have hs : angularStep =ᶠ[𝓝 u.2] fun _ => (1 : ℝ) := angularStep_eventuallyEq_one
          (by rw [hnorm, abs_of_pos h0]; linarith)
        obtain ⟨V, hVD, hV, hxV⟩ := eventually_nhds_iff.1 (hDev u hu 1 hs)
        exact hone hV hxV ⟨u, ⟨hu', hball, Or.inl (by simpa using h0)⟩, rfl⟩ hψp hψc
          (fun q' y hy => by simp [G, hVD y hy]) (hz0 1 hs)
    · -- above the axis
      have hV : φ u ∈ Wh 1 := ⟨u, ⟨hu', hball, by simpa using h1⟩, rfl⟩
      have hWo : IsOpen (Wh 1) := hemb.isOpenMap _ (isOpen_Ioo.prod (isOpen_ball.inter
        (isOpen_lt continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))))
      exact hone hWo hV (hWh 1 one_ne_zero hV).1.2 hψp' hψc'
        (fun q' y hy => by simp [G, hup q' y hy]) fun c => by
          rw [show C.tubeFun θ W (φ u) = _ from C.tubeFun_apply θ W u, hW _ hu.2.1 hu.2.2,
            lowerStep_eq_zero h1.le, mul_zero, zero_mul]
  exact ⟨bb, G, hb, hbc, hbd, hcl, hper, fun q x hx => (key q x hx).1,
    fun p hp => (key p.1 p.2 hp.2).2.continuousWithinAt⟩

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
