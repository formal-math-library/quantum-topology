/-
The forms on a slab of a collar with given periods and curvature at the puncture.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.SlabPrimitive
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TransportVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SliceLaplacian
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityBochner
import Canon.Lemmas.Manifold.FrameDerivLocal

/-!
# Forms with periods on a slab

Closed forms with given periods on a slab less the puncture are, near the puncture, changed by a
cut off covariant derivative to the angular form of the puncture. The forms so obtained are
smooth on the whole slab, have the periods given and have as covariant curl the puncture form of
the period round the puncture, which is linear in the periods.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_slabForms`: the forms.
-/

open InstantonFloer.Closed Set Filter Metric Topology
open scoped Manifold ContDiff Quaternion unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section Regular

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {Q : Type*} [TopologicalSpace Q] {V W : Set M} {f f' : Q → M → ℍ[ℝ]} {A : Q → Form M}

/-- A family of imaginary functions smooth on an open set and continuous there in parameter and
point with the derivatives along the frame. -/
private structure SlabRegular (e : OrientedFrame o) (V : Set M) (f : Q → M → ℍ[ℝ]) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen V
  /-- Each member is smooth on the set. -/
  smooth : ∀ q, ∀ y ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f q) y
  /-- Each member is imaginary on the set. -/
  re_eq_zero : ∀ q, ∀ y ∈ V, (f q y).re = 0
  /-- The family is continuous on the set. -/
  continuousOn : ContinuousOn (fun p : Q × M => f p.1 p.2) (univ ×ˢ V)
  /-- The derivatives are continuous on the set. -/
  continuousOn_deriv : ∀ i, ContinuousOn (fun p : Q × M => e.deriv i (f p.1) p.2) (univ ×ˢ V)

/-- A family equal to a regular one on a smaller open set is regular there. -/
private theorem SlabRegular.congr (h : SlabRegular e V f) (hW : IsOpen W) (hWV : W ⊆ V)
    (heq : ∀ q, ∀ y ∈ W, f' q y = f q y) : SlabRegular e W f' := by
  have he : ∀ q, ∀ y ∈ W, f' q =ᶠ[𝓝 y] f q := fun q y hy =>
    eventually_of_mem (hW.mem_nhds hy) (heq q)
  exact ⟨hW, fun q y hy => (h.smooth q y (hWV hy)).congr_of_eventuallyEq (he q y hy),
    fun q y hy => (congrArg _ (heq q y hy)).trans (h.re_eq_zero q y (hWV hy)),
    (h.continuousOn.mono (prod_mono subset_rfl hWV)).congr fun p hp => heq p.1 p.2 hp.2,
    fun i => ((h.continuousOn_deriv i).mono (prod_mono subset_rfl hWV)).congr fun p hp =>
      deriv_congr_germ e i (he p.1 p.2 hp.2)⟩

/-- Sums of regular families are regular. -/
private theorem SlabRegular.add (h : SlabRegular e V f) (h' : SlabRegular e V f') :
    SlabRegular e V fun q y => f q y + f' q y :=
  ⟨h.isOpen, fun q y hy => (h.smooth q y hy).add (h'.smooth q y hy),
    fun q y hy => by simp [h.re_eq_zero q y hy, h'.re_eq_zero q y hy],
    h.continuousOn.add h'.continuousOn,
    fun i => ((h.continuousOn_deriv i).add (h'.continuousOn_deriv i)).congr fun p hp =>
      e.deriv_fun_add i ((h.smooth p.1 p.2 hp.2).mdifferentiableAt (by simp))
        ((h'.smooth p.1 p.2 hp.2).mdifferentiableAt (by simp))⟩

/-- Smooth real multiples of regular families are regular. -/
private theorem SlabRegular.smul (h : SlabRegular e V f) {r : M → ℝ}
    (hr : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ r) : SlabRegular e V fun q y => r y • f q y := by
  have hd : ∀ i, Continuous (Manifold.frameDeriv e.toFun i r) := fun i =>
    (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun i) hr).continuous
  refine ⟨h.isOpen, fun q y hy => (hr y).smul (h.smooth q y hy),
    fun q y hy => by simp [h.re_eq_zero q y hy],
    (hr.continuous.comp continuous_snd).continuousOn.smul h.continuousOn, fun i => ?_⟩
  refine ((((hr.continuous.comp continuous_snd).continuousOn.smul (h.continuousOn_deriv i)).add
    (((hd i).comp continuous_snd).continuousOn.smul h.continuousOn))).congr fun p hp => ?_
  exact deriv_fun_smul_apply i ((hr p.2).mdifferentiableAt (by simp))
    ((h.smooth p.1 p.2 hp.2).mdifferentiableAt (by simp))

/-- Families of primitives of continuous forms are regular. -/
private theorem slabRegular_of_primitive (hV : IsOpen V)
    (hAc : ∀ c, Continuous fun p : Q × M => A p.1 c p.2) {b : Q → Form M}
    (hb : ∀ c, ContinuousOn (fun p : Q × M => b p.1 c p.2) (univ ×ˢ V))
    (h : ∀ q, IsPrimitiveOn e (A q) (b q) V (f q))
    (hf : ContinuousOn (fun p : Q × M => f p.1 p.2) (univ ×ˢ V)) : SlabRegular e V f := by
  refine ⟨hV, fun q y hy => (h q y hy).1, fun q y hy => (h q y hy).2.1, hf, fun i => ?_⟩
  refine ((hb i).sub (((hAc i).continuousOn.mul hf).sub (hf.mul (hAc i).continuousOn))).congr
    fun p hp => ?_
  simp only [← (h p.1 p.2 hp.2).2.2 i, covDeriv, Ring.lie_def, Pi.mul_apply, Pi.sub_apply]
  abel

/-- The covariant curl of a combination of forms smooth at the point. -/
private theorem starCovCurl_sum_smul {ι : Type*} {A : Form M} (s : Finset ι) (r : ι → ℝ)
    {b : ι → Form M} {x : M}
    (hb : ∀ j ∈ s, ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (b j k) x) (a : Fin 3) :
    starCovCurl e A (∑ j ∈ s, r j • b j) a x = ∑ j ∈ s, r j • starCovCurl e A (b j) a x := by
  classical
  have hd : ∀ t, t ⊆ s → ∀ i k,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((∑ j ∈ t, r j • b j) k) x ∧
        e.deriv i ((∑ j ∈ t, r j • b j) k) x = ∑ j ∈ t, r j • e.deriv i (b j k) x := by
    intro t ht i k
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Pi.zero_apply]
      exact ⟨mdifferentiableAt_const, Manifold.frameDeriv_eq_zero_of_eqOn isOpen_univ
        (fun _ _ => rfl) (mem_univ x) i⟩
    | insert j t hj ih =>
      obtain ⟨h1, h2⟩ := ih ((Finset.subset_insert j t).trans ht)
      have hbj := hb j (ht (Finset.mem_insert_self j t)) k
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      refine ⟨(hbj.const_smul (r j)).add h1, ?_⟩
      rw [show (r j • b j + ∑ j ∈ t, r j • b j) k = fun y => (r j • b j k) y +
        (∑ j ∈ t, r j • b j) k y from rfl,
        e.deriv_fun_add i (hbj.const_smul (r j)) h1, e.deriv_const_smul i (r j) hbj, h2]
  simp only [starCovCurl, (hd s subset_rfl _ _).2]
  simp only [Finset.sum_apply, Pi.smul_apply, Ring.lie_def, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_comm (r _)]

/-- The periods of a combination of closed forms along a loop. -/
private theorem period_sum_smul [T2Space M] {ι : Type*} {A : Form M} (hA : IsConnection A)
    {U : Set M} (hU : IsOpen U) (hflat : ∀ z ∈ U, ∀ a, starCurvature e A a z = 0)
    (s : Finset ι) (r : ι → ℝ) {b : ι → Form M} (hb : ∀ j, IsConnection (b j))
    (hcl : ∀ j, ∀ z ∈ U, ∀ a, starCovCurl e A (b j) a z = 0) {x : M} {p : Path x x}
    (hp : ∀ t, p t ∈ U) :
    period e A (∑ j ∈ s, r j • b j) p = ∑ j ∈ s, r j • period e A (b j) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact period_eq_zero_of_isPrimitiveOn hA isOpen_univ (ψ := 0)
      (fun z _ => ⟨contMDiffAt_const, by simp, fun a => by
        rw [covDeriv, show e.deriv a (0 : M → ℍ[ℝ]) z = 0 from
          Manifold.frameDeriv_eq_zero_of_eqOn isOpen_univ (fun _ _ => rfl) (mem_univ z) a]
        simp [Ring.lie_def]⟩) (fun _ => mem_univ _) rfl
  | insert j s hj ih =>
    have hs : IsConnection (∑ j ∈ s, r j • b j) :=
      Finset.sum_induction _ IsConnection (fun _ _ h h' => h.add h')
        (fun _ => ⟨contMDiff_const, fun _ => rfl⟩) fun j _ => (hb j).smul (r j)
    have hcs : ∀ z ∈ U, ∀ a, starCovCurl e A (∑ j ∈ s, r j • b j) a z = 0 := fun z hz a => by
      rw [starCovCurl_sum_smul s r (fun j _ k => ((hb j k).1 z).mdifferentiableAt (by simp))]
      exact Finset.sum_eq_zero fun j _ => by rw [hcl j z hz a, smul_zero]
    have hcj : ∀ z ∈ U, ∀ a, starCovCurl e A (r j • b j) a z = 0 := fun z hz a => by
      simpa using (starCovCurl_sum_smul ({j} : Finset ι) r
        (fun j _ k => ((hb j k).1 z).mdifferentiableAt (by simp)) a).trans
          (by simp [hcl j z hz a])
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      period_add hA ((hb j).smul (r j)) hs hU hflat hcj hcs hp,
      period_smul hA (hb j) hU hflat (hcl j) (r j) hp, ih]

end Regular

namespace CollarLayers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o o' : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame o'} {g : ℕ} (C : CollarLayers o g) {Q : Type*} [TopologicalSpace Q]
  {l' h' : ℝ} {A : Q → Form M} {Z F₃ : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup F₃]
  [Module ℝ F₃] {ι : Type*} [Fintype ι]

/-- **Forms on the slab with given periods**, linear in them, with the covariant curl `β` of the
period round the puncture: `β` is the curl of `-Wc dPc` times the parallel functions `η` near the
puncture and vanishes off it. -/
theorem exists_slabForms (hA : ∀ q, IsConnection (A q))
    (hAc : ∀ c, Continuous fun p : Q × M => A p.1 c p.2)
    (hflat : ∀ q, ∀ x ∈ C.heights (Ioo l' h'), ∀ c, starCurvature e (A q) c x = 0)
    {τ : Q → PathTransport (↥(C.collar '' (({C.disc 0}ᶜ : Set C.surface) ×ˢ Ioo l' h')))
      (unitary ℍ[ℝ])}
    (hτ : ∀ q, IsFlatTransport e (A q) Subtype.val (τ q)) (bas : Module.Basis ι ℝ Z)
    {P : ι → Q → ∀ {a b : ↥(C.collar '' (({C.disc 0}ᶜ : Set C.surface) ×ˢ Ioo l' h'))},
      Path a b → ℍ[ℝ]}
    (hre : ∀ i q {a b} (r : Path a b), (P i q r).re = 0)
    (hPc : ∀ i {a b} (r : Path a b), Continuous fun q => P i q r)
    (hlaw : ∀ i q {a b d} (r : Path a b) (r' : Path b d),
      P i q (r.trans r') = transportVector ((τ q).toFun r') (P i q r) + P i q r')
    (hhom : ∀ i q {a b} {r r' : Path a b}, r.Homotopic r' → P i q r = P i q r')
    (x₀ : ↥(C.collar '' (({C.disc 0}ᶜ : Set C.surface) ×ˢ Ioo l' h')))
    {x₁ : ↥(C.collar '' (({C.disc 0}ᶜ : Set C.surface) ×ˢ Ioo l' h'))} (m : Path x₁ x₁) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo l' h')
    (hm : ∀ t : I, (m t : M) = C.heightMap C.disc
      (t₀, !₂[Real.cos (2 * Real.pi * t), -Real.sin (2 * Real.pi * t)]))
    {k : Q → M → unitary ℍ[ℝ]}
    (hk : ∀ q, IsUnitGauge e (A q) (C.heightMap C.disc '' (Ioo l' h' ×ˢ ball 0 2)) (k q))
    (hkc : ContinuousOn (fun p : Q × M => (k p.1 p.2 : ℍ[ℝ]))
      (univ ×ˢ (C.heightMap C.disc '' (Ioo l' h' ×ˢ ball 0 2))))
    (hk1 : ∀ q, k q x₁ = 1) {R : Q → Z →ₗ[ℝ] F₃} {η : Q → F₃ →ₗ[ℝ] M → ℍ[ℝ]}
    (hη : ∀ i q, ∀ x ∈ C.heightMap C.disc '' (Ioo l' h' ×ˢ ball 0 2),
      η q (R q (bas i)) x = transportVector (k q x) (P i q m))
    {a₁ b₁ r₂ r₃ r₄ r₅ : ℝ} (hl : l' < a₁) (hh : b₁ < h') (hr₂ : 0 < r₂) (hr₂₃ : r₂ < r₃)
    (hr₃₄ : r₃ < r₄) (hr₄₅ : r₄ < r₅) (hr₅ : r₅ < 2) {θ : ℝ → ℝ} {J : Set ℝ} (hJ : IsCompact J)
    (hθJ : ∀ t ∉ J, θ t = 0) (hθs : ContDiff ℝ ∞ θ)
    (hθ : ∀ t ∈ Ioo a₁ b₁, θ =ᶠ[𝓝 t] fun _ => 1) {Wc Pc : E2 → ℝ}
    (hWt : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (C.tubeFun θ Wc)) (hPt : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (C.tubeFun θ Pc))
    (hWc : ∀ v, r₂ < ‖v‖ → ‖v‖ < r₅ → Wc v = lowerStep v)
    (hPc' : ∀ v, r₂ < ‖v‖ → ‖v‖ < r₅ → Pc v = angularStep v)
    {β : Q → F₃ →ₗ[ℝ] Form M}
    (hν : ∀ q u, ∀ x ∈ C.heightMap C.disc '' (Ioo a₁ b₁ ×ˢ ball 0 r₃), ∀ c,
      starCovCurl e (A q) (fun a y => -(C.tubeFun θ Wc y *
        Manifold.frameDeriv e.toFun a (C.tubeFun θ Pc) y) • η q u y) c x = β q u c x)
    (hβ0 : ∀ q u c, ∀ x ∈ C.heights (Ioo a₁ b₁),
      x ∉ C.heightMap C.disc '' (univ ×ˢ closedBall 0 r₃) → β q u c x = 0)
    (hβc : ∀ q u c, ContinuousOn (β q u c) (C.heights (Ioo a₁ b₁))) :
    ∃ w : Q → Z →ₗ[ℝ] Form M,
      (∀ q z c, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w q z c) (C.heights (Ioo a₁ b₁))) ∧
      (∀ q z c, ∀ x ∈ C.heights (Ioo a₁ b₁), (w q z c x).re = 0) ∧
      (∀ z c, ContinuousOn (fun p : Q × M => w p.1 z c p.2)
        (univ ×ˢ C.heights (Ioo a₁ b₁))) ∧
      (∀ z c i, ContinuousOn (fun p : Q × M => e.deriv i (w p.1 z c) p.2)
        (univ ×ˢ C.heights (Ioo a₁ b₁))) ∧
      (∀ q z, ∀ x ∈ C.heights (Ioo a₁ b₁), ∀ c,
        starCovCurl e (A q) (w q z) c x = β q (R q z) c x) ∧
      ∀ q z (p : Path x₀ x₀),
        (∀ t, (p t : M) ∈ C.collar '' ((C.disc '' closedBall 0 r₄)ᶜ ×ˢ Ioo a₁ b₁)) →
        period e (A q) (w q z) (p.map continuous_subtype_val) =
          ∑ i, bas.repr z i • P i q p := by
  set φ := C.heightMap C.disc
  have hemb : IsOpenEmbedding φ := C.isOpenEmbedding_tube
  have hWd : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y =>
      -(C.tubeFun θ Wc y * Manifold.frameDeriv e.toFun a (C.tubeFun θ Pc) y) := fun a =>
    (hWt.mul (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun a) hPt)).neg
  -- the closed forms and their primitives
  choose b G hb hbc hbd hcl hper hG hGc using fun i => C.exists_periodFormsPrimitive hA hAc hflat
    hτ (P := P i) (hre i) (hPc i) (hlaw i) (hhom i) x₀ m ht₀ hm hk hkc hk1 hl le_rfl le_rfl hh
    hr₂ le_rfl hr₅ hθ hPt hWc hPc'
  -- the cut off
  let bump : ContDiffBump (0 : E2) := ⟨r₃, r₄, hr₂.trans hr₂₃, hr₃₄⟩
  set κ := C.tubeFun θ bump
  have hbump : ∀ v ∉ closedBall (0 : E2) r₄, bump v = 0 := fun v hv =>
    bump.zero_of_le_dist (not_le.1 (fun h => hv (mem_closedBall.2 h))).le
  have hκ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ κ :=
    C.contMDiff_tubeFun hJ (isCompact_closedBall _ _) hθJ hbump hθs bump.contDiff
  have hκd : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (Manifold.frameDeriv e.toFun a κ) := fun a =>
    Manifold.contMDiff_frameDeriv (e.contMDiff_toFun a) hκ
  let ν : ι → Q → Form M := fun i q a y =>
    -(C.tubeFun θ Wc y * Manifold.frameDeriv e.toFun a (C.tubeFun θ Pc) y) •
      η q (R q (bas i)) y
  let wi : ι → Q → Form M := fun i q a y => (1 - κ y) • b i q a y +
    ((-Manifold.frameDeriv e.toFun a κ y) • G i q y + κ y • ν i q a y)
  -- the three parts of the slab
  set T := φ '' (Ioo l' h' ×ˢ ball (0 : E2) 2)
  set V₁ := φ '' (Ioo a₁ b₁ ×ˢ ball (0 : E2) r₃)
  set V₂ := φ '' (Ioo a₁ b₁ ×ˢ {v : E2 | r₂ < ‖v‖ ∧ ‖v‖ < r₅})
  set V₃ := C.collar '' ((C.disc '' closedBall (0 : E2) r₄)ᶜ ×ˢ Ioo a₁ b₁)
  set S := C.collar '' ((C.disc '' closedBall (0 : E2) r₂)ᶜ ×ˢ Ioo a₁ b₁)
  have hopen : ∀ r : ℝ, IsOpen (C.collar '' ((C.disc '' closedBall (0 : E2) r)ᶜ ×ˢ Ioo a₁ b₁)) :=
    fun r => C.isLocalDiffeomorph.isOpenMap _ ((((isCompact_closedBall (0 : E2) r).image
      C.isLocalDiffeomorph_disc.contMDiff.continuous).isClosed.isOpen_compl).prod isOpen_Ioo)
  have hT : IsOpen T := hemb.isOpenMap _ (isOpen_Ioo.prod isOpen_ball)
  have hV₁ : IsOpen V₁ := hemb.isOpenMap _ (isOpen_Ioo.prod isOpen_ball)
  have hV₂ : IsOpen V₂ := hemb.isOpenMap _ (isOpen_Ioo.prod
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)))
  have hV₃ : IsOpen V₃ := hopen r₄
  have hV₁T : V₁ ⊆ T := image_mono (Set.prod_mono (Ioo_subset_Ioo hl.le hh.le)
    (ball_subset_ball (by linarith)))
  have hV₂T : V₂ ⊆ T := image_mono (Set.prod_mono (Ioo_subset_Ioo hl.le hh.le) fun v hv =>
    mem_ball_zero_iff.2 (hv.2.trans hr₅))
  have hV₃S : V₃ ⊆ S := image_mono (Set.prod_mono (compl_subset_compl.2
    (image_mono (closedBall_subset_closedBall (by linarith)))) subset_rfl)
  have hV₂S : V₂ ⊆ S := by
    rintro _ ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
    refine ⟨(C.disc u.2, u.1), ⟨?_, hu₁⟩, rfl⟩
    rintro ⟨v, hv, he⟩
    have := C.injective_disc he ▸ mem_closedBall_zero_iff.1 hv
    linarith [hu₂.1]
  have hSflat : ∀ q, ∀ x ∈ S, ∀ c, starCurvature e (A q) c x = 0 := fun q x hx =>
    hflat q x (image_mono (Set.prod_mono (subset_univ _) (Ioo_subset_Ioo hl.le hh.le)) hx)
  have hcover : ∀ x ∈ C.heights (Ioo a₁ b₁), x ∈ V₁ ∪ V₂ ∪ V₃ := by
    rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    by_cases hp : p ∈ C.disc '' closedBall (0 : E2) r₄
    · obtain ⟨v, hv, rfl⟩ := hp
      refine Or.inl ?_
      by_cases h : ‖v‖ < r₃
      · exact Or.inl ⟨(t, v), ⟨ht, mem_ball_zero_iff.2 h⟩, rfl⟩
      · exact Or.inr ⟨(t, v), ⟨ht, hr₂₃.trans_le (not_lt.1 h),
          (mem_closedBall_zero_iff.1 hv).trans_lt hr₄₅⟩, rfl⟩
    · exact Or.inr ⟨(p, t), ⟨hp, ht⟩, rfl⟩
  have hκ1 : ∀ y ∈ V₁, κ y = 1 := by
    rintro _ ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
    rw [show κ (φ u) = _ from C.tubeFun_apply θ bump u, (hθ _ hu₁).self_of_nhds, one_mul,
      bump.one_of_mem_closedBall (ball_subset_closedBall hu₂)]
  have hκ3 : ∀ y ∈ V₃, κ y = 0 := by
    rintro _ ⟨⟨p, t⟩, ⟨hp, -⟩, rfl⟩
    by_cases h : ∃ s, φ s = C.collar (p, t)
    · obtain ⟨s, hs⟩ := h
      rw [← hs, show κ (φ s) = _ from C.tubeFun_apply θ bump s, hbump _ fun hv =>
        hp ⟨s.2, hv, (Prod.ext_iff.1 (C.injective hs)).1⟩, mul_zero]
    · exact Function.extend_apply' _ _ _ h
  have hwi₁ : ∀ i q a, ∀ y ∈ V₁, wi i q a y = ν i q a y := fun i q a y hy => by
    simp [wi, hκ1 y hy, Manifold.frameDeriv_eq_zero_of_eqOn hV₁ hκ1 hy a]
  have hwi₃ : ∀ i q a, ∀ y ∈ V₃, wi i q a y = b i q a y := fun i q a y hy => by
    simp [wi, hκ3 y hy, Manifold.frameDeriv_eq_zero_of_eqOn hV₃ hκ3 hy a]
  -- regularity
  have hTc : ∀ i, ContinuousOn (fun p : Q × M => transportVector (k p.1 p.2) (P i p.1 m))
      (univ ×ˢ T) := fun i =>
    ((hkc.star.mul ((hPc i m).comp continuous_fst).continuousOn).mul hkc).congr fun _ _ => rfl
  have hT0 : ∀ i, SlabRegular e T fun q y => η q (R q (bas i)) y := fun i => by
    have h1 : ∀ q, IsPrimitiveOn e (A q) 0 T fun y => transportVector (k q y) (P i q m) :=
      fun q => isPrimitiveOn_transportVector hT (hk q) (hre i q m)
    refine (slabRegular_of_primitive hT hAc (b := fun _ => 0) (fun _ => continuousOn_const) h1
      (hTc i)).congr hT
      subset_rfl fun q y hy => hη i q y hy
  have hν' : ∀ i a, SlabRegular e T fun q => ν i q a := fun i a => (hT0 i).smul (hWd a)
  have hbr : ∀ i a, SlabRegular e univ fun q => b i q a := fun i a =>
    ⟨isOpen_univ, fun q y _ => (hb i q a).1 y, fun q y _ => (hb i q a).2 y,
      (hbc i a).continuousOn, fun j => (hbd i a j).continuousOn⟩
  have hGr : ∀ i, SlabRegular e V₂ (G i) := fun i => by
    refine slabRegular_of_primitive hV₂ hAc (fun c => ?_) (hG i) (hGc i)
    have hd : Continuous fun p : Q × M =>
        C.tubeFun θ Wc p.2 * Manifold.frameDeriv e.toFun c (C.tubeFun θ Pc) p.2 :=
      (hWt.continuous.mul (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun c)
        hPt).continuous).comp continuous_snd
    exact (hbc i c).continuousOn.add
      (hd.continuousOn.smul ((hTc i).mono (prod_mono subset_rfl hV₂T)))
  have hreg : ∀ i a, ∀ x ∈ C.heights (Ioo a₁ b₁), ∃ V, x ∈ V ∧
      SlabRegular e V fun q => wi i q a := fun i a x hx => by
    rcases hcover x hx with (h | h) | h
    · exact ⟨V₁, h, (hν' i a).congr hV₁ hV₁T fun q => hwi₁ i q a⟩
    · exact ⟨V₂, h, ((((hbr i a).congr hV₂ (subset_univ _) fun _ _ _ => rfl).smul
        (contMDiff_const.sub hκ)).add (((hGr i).smul (hκd a).neg).add
          (((hν' i a).congr hV₂ hV₂T fun _ _ _ => rfl).smul hκ)))⟩
    · exact ⟨V₃, h, (hbr i a).congr hV₃ (subset_univ _) fun q => hwi₃ i q a⟩
  -- the curl of each form
  have hcurl : ∀ i q c, ∀ x ∈ C.heights (Ioo a₁ b₁), x ∉ V₁ →
      starCovCurl e (A q) (wi i q) c x = 0 := fun i q c x hx hx₁ => by
    rcases hcover x hx with (h | h) | h
    · exact absurd h hx₁
    · obtain ⟨F, hF, hFre, hFe⟩ := exists_imaginary_eventuallyEq hV₂
        (f := fun z => -κ z • G i q z) (fun y hy => (hκ y).neg.smul ((hGr i).smooth q y hy))
        (fun y hy => by simp [(hGr i).re_eq_zero q y hy]) h
      have he : ∀ a, wi i q a =ᶠ[𝓝 x] (b i q + covDeriv e (A q) F) a := fun a => by
        filter_upwards [hV₂.mem_nhds h, hFe.eventuallyEq_nhds] with y hy hy'
        have h3 := ((hG i q) y hy).2.2 a
        have h4 : covDeriv e (A q) (fun z => -κ z • G i q z) a y =
            -κ y • covDeriv e (A q) (G i q) a y +
              Manifold.frameDeriv e.toFun a (fun z => -κ z) y • G i q y := by
          simp only [covDeriv, deriv_fun_smul_apply a ((hκ.neg y).mdifferentiableAt (by simp))
            (((hGr i).smooth q y hy).mdifferentiableAt (by simp)), Ring.lie_def, mul_smul_comm,
            smul_mul_assoc, smul_add, smul_sub]
          abel
        have h5 : Manifold.frameDeriv e.toFun a (fun z => -κ z) y =
            -Manifold.frameDeriv e.toFun a κ y := by
          simp only [Manifold.frameDeriv]
          rw [show (fun z => -κ z) = -κ from rfl, mfderiv_neg]
          rfl
        simp only [Pi.add_apply, covDeriv_congr_germ hy']
        rw [h4, h5]
        simp only [h3, wi, ν, hη i q y (hV₂T hy)]
        module
      rw [starCovCurl_congr_germ he, starCovCurl_add_apply e (A q)
        (fun j => ((hb i q j).1 x).mdifferentiableAt (by simp))
        (fun j => ((contMDiff_covDeriv e (hA q) hF j) x).mdifferentiableAt (by simp)),
        hcl i q x (hV₂S h) c, starCovCurl_congr_germ (b' := covDeriv e (A q) F) (fun _ => .rfl),
        zero_add, starCovCurl_covDeriv_eq_zero (hA q) hV₂ (f := F) (fun y _ => hF y)
          (fun y _ => hFre y) h (hSflat q x (hV₂S h))]
    · rw [starCovCurl_congr_germ (b' := b i q) fun a =>
        eventually_of_mem (hV₃.mem_nhds h) (hwi₃ i q a)]
      exact hcl i q x (hV₃S h) c
  -- the forms
  let w : Q → Z →ₗ[ℝ] Form M := fun q => ∑ i, (bas.coord i).smulRight (wi i q)
  have hw : ∀ q z, w q z = ∑ i, bas.repr z i • wi i q := fun q z => by simp [w]
  have hsum : ∀ z a, ∀ x ∈ C.heights (Ioo a₁ b₁), ∃ V, x ∈ V ∧
      SlabRegular e V fun q => w q z a := fun z a x hx => by
    choose V hxV hV using fun i => hreg i a x hx
    have hVo : IsOpen (⋂ i, V i) := isOpen_iInter_of_finite fun i => (hV i).isOpen
    suffices h : ∀ s : Finset ι, SlabRegular e (⋂ i, V i)
        fun q y => ∑ i ∈ s, bas.repr z i • wi i q a y from
      ⟨_, mem_iInter.2 hxV, (h Finset.univ).congr hVo subset_rfl fun q y _ => by simp [hw]⟩
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨hVo, fun q y _ => by simpa using contMDiffAt_const, fun q y _ => by simp,
        by simpa using continuousOn_const,
        fun i => (continuousOn_const (c := (0 : ℍ[ℝ]))).congr fun p _ =>
          Manifold.frameDeriv_eq_zero_of_eqOn isOpen_univ (fun _ _ => Finset.sum_empty)
            (mem_univ p.2) i⟩
    | insert j s hj ih =>
      refine ((((hV j).congr hVo (iInter_subset _ j) fun _ _ _ => rfl).smul
        (contMDiff_const (c := bas.repr z j))).add ih).congr hVo subset_rfl fun q y _ => ?_
      rw [Finset.sum_insert hj]
  refine ⟨w, fun q z c x hx => ?_, fun q z c x hx => ?_, fun z c => ?_, fun z c i => ?_,
    fun q z x hx c => ?_, fun q z p hp => ?_⟩
  · obtain ⟨V, hxV, hV⟩ := hsum z c x hx
    exact (hV.smooth q x hxV).contMDiffWithinAt
  · obtain ⟨V, hxV, hV⟩ := hsum z c x hx
    exact hV.re_eq_zero q x hxV
  · intro p hp
    obtain ⟨V, hxV, hV⟩ := hsum z c p.2 hp.2
    exact (hV.continuousOn.continuousAt
      ((isOpen_univ.prod hV.isOpen).mem_nhds ⟨trivial, hxV⟩)).continuousWithinAt
  · intro p hp
    obtain ⟨V, hxV, hV⟩ := hsum z c p.2 hp.2
    exact ((hV.continuousOn_deriv i).continuousAt
      ((isOpen_univ.prod hV.isOpen).mem_nhds ⟨trivial, hxV⟩)).continuousWithinAt
  · -- the curl
    by_cases h : x ∈ V₁
    · rw [← hν q (R q z) x h c]
      refine starCovCurl_congr_germ (fun a => eventually_of_mem (hV₁.mem_nhds h) fun y hy => ?_) c
      simp only [hw, Finset.sum_apply, Pi.smul_apply, hwi₁ _ q a y hy, ν]
      conv_rhs => rw [← bas.sum_repr z]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    · rw [hw, starCovCurl_sum_smul _ _ fun i _ a => by
        obtain ⟨V, hxV, hV⟩ := hreg i a x hx
        exact (hV.smooth q x hxV).mdifferentiableAt (by simp)]
      rw [Finset.sum_eq_zero fun i _ => by rw [hcurl i q c x hx h, smul_zero]]
      symm
      by_cases h' : x ∈ φ '' (univ ×ˢ closedBall (0 : E2) r₃)
      · obtain ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩ := h'
        have ht : t ∈ Ioo a₁ b₁ := C.collar_mem_heights.1 hx
        have hvn : ‖v‖ = r₃ := le_antisymm (mem_closedBall_zero_iff.1 hv)
          (not_lt.1 fun h' => h ⟨(t, v), ⟨ht, mem_ball_zero_iff.2 h'⟩, rfl⟩)
        have hc : Continuous fun s : ℝ => φ (t, s • v) :=
          hemb.continuous.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
        have h1 : Tendsto (fun s : ℝ => β q (R q z) c (φ (t, s • v))) (𝓝[>] 1)
            (𝓝 (β q (R q z) c (φ (t, v)))) := by
          have := (hβc q (R q z) c).continuousAt
            ((C.isOpen_heights isOpen_Ioo).mem_nhds hx)
          refine Tendsto.comp this ?_
          simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with s hs
        refine (hβ0 q _ c _ (C.collar_mem_heights.2 ht) ?_).symm
        rintro ⟨u, ⟨-, hu⟩, he⟩
        rw [(Prod.ext_iff.1 (hemb.injective he)).2, mem_closedBall_zero_iff, norm_smul, hvn,
          Real.norm_eq_abs, abs_of_pos (one_pos.trans hs)] at hu
        nlinarith [mem_Ioi.1 hs]
      · exact hβ0 q _ c x hx h'
  · -- the periods
    have hp' : ∀ t, p.map continuous_subtype_val t ∈ V₃ := hp
    rw [period_congr (b₁ := ∑ i, bas.repr z i • b i q) (hA q) (hA q) hV₃ (fun _ _ _ => rfl)
      (fun y hy a => by simp [hw, hwi₃ _ q a y hy]) hp',
      period_sum_smul (hA q) hV₃ (fun y hy => hSflat q y (hV₃S hy)) _ _ (fun i => hb i q)
        (fun i y hy => hcl i q y (hV₃S hy)) hp']
    exact Finset.sum_congr rfl fun i _ => by rw [hper i q p fun t => hV₃S (hp t)]

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
