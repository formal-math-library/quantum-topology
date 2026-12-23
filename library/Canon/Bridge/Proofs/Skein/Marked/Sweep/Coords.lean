/-
Framings carried along a move which is given in coordinates.
-/
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Framings in coordinates

A path in a manifold moves inside the image of coordinates, keeping a velocity transverse to one
linear form.  A field of vectors along the first path, independent of its velocity, is first
pushed into the kernel of the form and then kept constant in the coordinates.  So it is carried to
all the paths.

## Main results

* `Skein.MarkedBridge.exists_coordVector`: the coordinates of a smooth field of vectors.
* `Skein.MarkedBridge.exists_framing_move`: the field carried along the move.
-/

noncomputable section

open Set Filter Bundle Function Canon
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : E → M} {U : Set E}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
/-- Vectors pushed forward from coordinates vary smoothly. -/
theorem contMDiffOn_push (hK : ContMDiffOn 𝓘(ℝ, E) I ∞ K U) (hU : UniqueDiffOn ℝ U) {D : Set P}
    {c q : P → E} (hc : ContDiffOn ℝ ∞ c D) (hcU : MapsTo c D U) (hq : ContDiffOn ℝ ∞ q D) :
    ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
      (fun p => (⟨K (c p), mfderivWithin 𝓘(ℝ, E) I K U (c p) (q p)⟩ : TangentBundle I M)) D := by
  have h : ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞ (fun z : E × E =>
      tangentMapWithin 𝓘(ℝ, E) I K U ⟨z.1, z.2⟩) (U ×ˢ univ) :=
    (hK.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hU.uniqueMDiffOn).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E))).contMDiffOn fun z hz => hz.1
  exact h.comp (hc.prodMk hq).contMDiffOn fun p hp => ⟨hcU hp, trivial⟩

omit [FiniteDimensional ℝ V] in
/-- The coordinates of a smooth field of vectors over coordinates with bijective differentials are
smooth. -/
theorem exists_coordVector (hK : ContMDiffOn 𝓘(ℝ, E) I ∞ K U) (hU : UniqueDiffOn ℝ U)
    (hKd : ∀ y ∈ U, Bijective (mfderivWithin 𝓘(ℝ, E) I K U y)) {D : Set P} {c : P → E}
    (hc : ContDiffOn ℝ ∞ c D) (hcU : MapsTo c D U) {G : P → TangentBundle I M}
    (hG : ContMDiffOn 𝓘(ℝ, P) I.tangent ∞ G D) (hGp : ∀ p ∈ D, (G p).proj = K (c p)) :
    ∃ q : P → E, ContDiffOn ℝ ∞ q D ∧
      ∀ p ∈ D, (mfderivWithin 𝓘(ℝ, E) I K U (c p) (q p) : V) = (G p).2 := by
  classical
  let q : P → E := fun p =>
    if h : ∃ v : E, (mfderivWithin 𝓘(ℝ, E) I K U (c p) v : V) = (G p).2 then h.choose else 0
  have hq : ∀ p ∈ D, (mfderivWithin 𝓘(ℝ, E) I K U (c p) (q p) : V) = (G p).2 := fun p hp => by
    have h : ∃ v : E, (mfderivWithin 𝓘(ℝ, E) I K U (c p) v : V) = (G p).2 :=
      (hKd _ (hcU hp)).2 _
    simp only [q, dif_pos h]
    exact h.choose_spec
  refine ⟨q, fun p₀ hp₀ => ?_, hq⟩
  set x := K (c p₀)
  set U' := U ∩ K ⁻¹' (extChartAt I x).source
  have hU' : ∃ W, IsOpen W ∧ U' = U ∩ W := by
    obtain ⟨W, hW, hWe⟩ := (continuousOn_iff'.1 hK.continuousOn) _ (isOpen_extChartAt_source (I :=
        I) x)
    exact ⟨W, hW, by rw [show U' = K ⁻¹' (extChartAt I x).source ∩ U from inter_comm _ _, hWe,
      inter_comm]⟩
  obtain ⟨W, hWo, hWe⟩ := hU'
  have hUd : UniqueDiffOn ℝ U' := hWe ▸ hU.inter hWo
  set f : E → V := extChartAt I x ∘ K
  have hf : ContDiffOn ℝ ∞ f U' := by
    refine contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.comp ?_ (hK.mono inter_subset_left)
      fun y hy => hy.2)
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hder : ∀ y ∈ U', ∀ v : E, fderivWithin ℝ f U' y v =
      mfderiv I 𝓘(ℝ, V) (extChartAt I x) (K y) (mfderivWithin 𝓘(ℝ, E) I K U y v) := by
    intro y hy v
    have hκ : MDifferentiableAt I 𝓘(ℝ, V) (extChartAt I x) (K y) :=
      mdifferentiableAt_extChartAt (by simpa using hy.2)
    have hd : MDifferentiableWithinAt 𝓘(ℝ, E) I K U' y :=
      ((hK y hy.1).mono inter_subset_left).mdifferentiableWithinAt (by simp)
    rw [← mfderivWithin_eq_fderivWithin, mfderiv_comp_mfderivWithin y hκ hd (hUd y
        hy).uniqueMDiffWithinAt]
    have e : mfderivWithin 𝓘(ℝ, E) I K U' y = mfderivWithin 𝓘(ℝ, E) I K U y := by
      rw [hWe]
      refine mfderivWithin_congr_set ?_
      filter_upwards [hWo.mem_nhds (hWe ▸ hy : y ∈ U ∩ W).2] with z hz
      exact propext ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
    rw [e]
    rfl
  have hbij : ∀ y ∈ U', Bijective (fderivWithin ℝ f U' y) := fun y hy => by
    have h : (fderivWithin ℝ f U' y : E → V) = fun v =>
        mfderiv I 𝓘(ℝ, V) (extChartAt I x) (K y) (mfderivWithin 𝓘(ℝ, E) I K U y v) :=
      funext (hder y hy)
    rw [h]
    exact (isInvertible_mfderiv_extChartAt hy.2).bijective.comp (hKd y hy.1)
  have hD' : ∀ᶠ p in 𝓝[D] p₀, p ∈ D ∧ c p ∈ U' := by
    filter_upwards [self_mem_nhdsWithin, ((hK (c p₀) (hcU hp₀)).continuousWithinAt.comp
      (hc.continuousOn p₀ hp₀) hcU).preimage_mem_nhdsWithin
        ((isOpen_extChartAt_source (I := I) x).mem_nhds (mem_extChartAt_source x))] with p hp hp'
    exact ⟨hp, hcU hp, hp'⟩
  have hp₀' : c p₀ ∈ U' := ⟨hcU hp₀, mem_extChartAt_source x⟩
  have hL : ContDiffWithinAt ℝ ∞ (fun p => fderivWithin ℝ f U' (c p)) D p₀ :=
    (((hf.fderivWithin hUd (m := ∞) le_rfl) _ hp₀').comp p₀
      ((hc p₀ hp₀).mono inter_subset_left) (fun p hp => hp.2)).mono_of_mem_nhdsWithin
        (s := D ∩ c ⁻¹' U') (hD'.mono fun p hp => hp)
  obtain ⟨e, he⟩ : ∃ e : E ≃L[ℝ] V, (e : E →L[ℝ] V) = fderivWithin ℝ f U' (c p₀) :=
    ⟨(LinearEquiv.ofBijective _ (hbij _ hp₀')).toContinuousLinearEquiv, by ext; rfl⟩
  have hinv : ContDiffWithinAt ℝ ∞ (fun p => (fderivWithin ℝ f U' (c p)).inverse) D p₀ := by
    have h := contDiffAt_map_inverse (n := ∞) e
    rw [he] at h
    exact h.comp_contDiffWithinAt p₀ hL
  have hw : ContDiffWithinAt ℝ ∞ (fun p => (Canon.Skein.tangentCoord I x (G p)).2) D p₀ := by
    have hmem : TotalSpace.proj ⁻¹' (extChartAt I x).source ∈ 𝓝 (G p₀) :=
      ((isOpen_extChartAt_source (I := I) x).preimage (FiberBundle.continuous_proj V _)).mem_nhds
          (by
        rw [mem_preimage, hGp p₀ hp₀]; exact mem_extChartAt_source x)
    have h : ContDiffWithinAt ℝ ∞ (fun p => Canon.Skein.tangentCoord I x (G p)) D p₀ :=
      contMDiffWithinAt_iff_contDiffWithinAt.1
        (((Canon.Skein.contMDiffOn_tangentCoord x).contMDiffAt hmem).comp_contMDiffWithinAt p₀
          (hG p₀ hp₀))
    exact h.snd
  refine (hinv.clm_apply hw).congr_of_eventuallyEq_of_mem ?_ hp₀
  filter_upwards [hD'] with p ⟨hp, hp'⟩
  obtain ⟨e', he'⟩ : ∃ e' : E ≃L[ℝ] V, (e' : E →L[ℝ] V) = fderivWithin ℝ f U' (c p) :=
    ⟨(LinearEquiv.ofBijective _ (hbij _ hp')).toContinuousLinearEquiv, by ext; rfl⟩
  have key : (Canon.Skein.tangentCoord I x (G p)).2 = fderivWithin ℝ f U' (c p) (q p) := by
    rw [hder _ hp', hq p hp]
    show mfderiv I 𝓘(ℝ, V) (extChartAt I x) (G p).proj (G p).2 = _
    rw [hGp p hp]
  show q p = _
  rw [key, ← he', ContinuousLinearMap.inverse_equiv]
  exact (e'.symm_apply_apply _).symm

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The velocity of a path given in coordinates. -/
theorem mfderivWithin_comp_coords (hK : ContMDiffOn 𝓘(ℝ, E) I ∞ K U) {γ : ℝ → M} {c : ℝ → E}
    {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s)
    (hc : ∀ᶠ u in 𝓝[s] t, c u ∈ U) (hcd : DifferentiableWithinAt ℝ c s t)
    (he : γ =ᶠ[𝓝[s] t] K ∘ c) :
    (mfderivWithin 𝓘(ℝ) I γ s t (1 : ℝ) : V) =
      mfderivWithin 𝓘(ℝ, E) I K U (c t) (derivWithin c s t) := by
  obtain ⟨W, hW, hWs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hc
  have hs' : mfderivWithin 𝓘(ℝ) I γ s t = mfderivWithin 𝓘(ℝ) I (K ∘ c) (s ∩ W) t := by
    rw [he.mfderivWithin_eq (he.self_of_nhdsWithin ht)]
    refine (mfderivWithin_congr_set ?_).symm
    filter_upwards [hW] with z hz
    exact propext ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
  have htW : t ∈ W := mem_of_mem_nhds hW
  rw [hs', mfderivWithin_comp (I' := 𝓘(ℝ, E)) t
    ((hK _ (hWs ⟨htW, ht⟩)).mdifferentiableWithinAt (by simp))
    ((hcd.mono inter_subset_left).mdifferentiableWithinAt)
    (fun u hu => hWs ⟨hu.2, hu.1⟩) (hs.inter hW).uniqueMDiffWithinAt]
  show (mfderivWithin 𝓘(ℝ, E) I K U (c t) (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) c (s ∩ W) t (1 : ℝ)) : V) = _
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_inter hW]
  rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Independence is seen in coordinates. -/
theorem linearIndependent_pair_push {y : E}
    (hKd : Bijective (mfderivWithin 𝓘(ℝ, E) I K U y)) (v w : E) :
    LinearIndependent ℝ (M := V) ![mfderivWithin 𝓘(ℝ, E) I K U y v,
        mfderivWithin 𝓘(ℝ, E) I K U y w] ↔ LinearIndependent ℝ ![v, w] := by
  have h := (mfderivWithin 𝓘(ℝ, E) I K U y).toLinearMap.linearIndependent_iff
    (v := ![v, w]) (LinearMap.ker_eq_bot.2 hKd.1)
  rw [show (![mfderivWithin 𝓘(ℝ, E) I K U y v, mfderivWithin 𝓘(ℝ, E) I K U y w] : Fin 2 → V) =
    fun i => (mfderivWithin 𝓘(ℝ, E) I K U y) (![v, w] i) from funext fun i => by
      fin_cases i <;> rfl]
  exact h

omit [FiniteDimensional ℝ E] in
/-- A vector pushed along one with nonzero value under a form stays independent of it, and of
every such vector when it has been pushed into the kernel. -/
theorem linearIndependent_pair_sub {ℓ : E →L[ℝ] ℝ} {v w v' : E}
    (h : LinearIndependent ℝ ![v, w]) (hv : ℓ v ≠ 0) (hv' : ℓ v' ≠ 0) {r : ℝ}
    (hr : v' = v ∨ r = ℓ w / ℓ v) : LinearIndependent ℝ ![v', w - r • v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b hab
  rcases hr with rfl | rfl
  · obtain ⟨h1, h2⟩ := h (a - b * r) b (by rw [← hab]; module)
    refine ⟨?_, h2⟩
    rw [h2] at h1
    linarith
  · have h0 := congrArg ℓ hab
    simp only [map_add, map_smul, map_sub, map_zero, smul_eq_mul, div_mul_cancel₀ _ hv,
      sub_self, mul_zero, add_zero] at h0
    have ha : a = 0 := (mul_eq_zero.1 h0).resolve_right hv'
    rw [ha, zero_smul, zero_add, smul_eq_zero] at hab
    refine ⟨ha, hab.resolve_right fun hw => ?_⟩
    obtain ⟨-, h2⟩ := h (ℓ w / ℓ v) (-1) (by rw [sub_eq_zero] at hw; rw [← hw]; module)
    norm_num at h2

omit [FiniteDimensional ℝ V] in
/-- **A framing carried along a move in coordinates.**  On `J` the paths `Γ u` are `K ∘ c u`, and
off the compact interval `[k₀, k₁]` they rest.  A field `G` along the first path, independent of
its velocity, extends to fields along the paths `Γ (τ u)`.  An end in `[k₀, k₁]` at which the
coordinates of the first vector lie in the kernel keeps its coordinates. -/
theorem exists_framing_move (hK : ContMDiffOn 𝓘(ℝ, E) I ∞ K U) (hU : UniqueDiffOn ℝ U)
    (hKd : ∀ y ∈ U, Bijective (mfderivWithin 𝓘(ℝ, E) I K U y)) {ℓ : E →L[ℝ] ℝ}
    {Γ : ℝ × ℝ → M}
    {G : ℝ → TangentBundle I M} (hG : ContMDiffOn 𝓘(ℝ) I.tangent ∞ G (Icc 0 1))
    (hGp : ∀ t ∈ Icc (0 : ℝ) 1, (G t).proj = Γ (0, t))
    (hGi : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ (M := V)
      ![mfderivWithin 𝓘(ℝ) I (fun s => Γ (0, s)) (Icc 0 1) t (1 : ℝ), (G t).2])
    {j₀ k₀ k₁ j₁ : ℝ} (hj : j₀ < k₀) (hj' : k₁ < j₁) {c : ℝ × ℝ → E}
    (hc : ContDiffOn ℝ ∞ c (Icc 0 1 ×ˢ (Icc 0 1 ∩ Ioo j₀ j₁)))
    (hcU : MapsTo c (Icc 0 1 ×ˢ (Icc 0 1 ∩ Ioo j₀ j₁)) U)
    (hΓc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, Γ (u, t) = K (c (u, t)))
    (hrest : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc k₀ k₁ → Γ (u, t) = Γ (0, t))
    (hcrest : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁, t ∉ Icc k₀ k₁ →
      c (u, t) = c (0, t))
    (hℓ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁,
      ℓ (derivWithin (fun s => c (u, s)) (Icc 0 1) t) ≠ 0) :
    ∃ (τ : ℝ → ℝ) (Φ : ℝ × ℝ → TangentBundle I M), ContDiff ℝ ∞ τ ∧
      (∀ u, τ u ∈ Icc (0 : ℝ) 1) ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = G t) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (Φ (u, t)).proj = Γ (τ u, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ (M := V)
        ![mfderivWithin 𝓘(ℝ) I (fun s => Γ (τ u, s)) (Icc 0 1) t (1 : ℝ), (Φ (u, t)).2]) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo j₀ j₁ → Φ (u, t) = G t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ Icc k₀ k₁, ∀ q : E, ℓ q = 0 →
        (mfderivWithin 𝓘(ℝ, E) I K U (c (0, t)) q : V) = (G t).2 →
        ∀ u ∈ Icc (0 : ℝ) 1, Φ (u, t) =
          ⟨K (c (τ u, t)), mfderivWithin 𝓘(ℝ, E) I K U (c (τ u, t)) q⟩ := by
  classical
  set J := Icc (0 : ℝ) 1 ∩ Ioo j₀ j₁
  have hJu : UniqueDiffOn ℝ J := (uniqueDiffOn_Icc zero_lt_one).inter isOpen_Ioo
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- coordinates of the first field and velocity
  set c₀ : ℝ → E := fun t => c (0, t)
  have hc₀ : ContDiffOn ℝ ∞ c₀ J :=
    hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => ⟨h00, ht⟩
  have hc₀U : MapsTo c₀ J U := fun t ht => hcU ⟨h00, ht⟩
  obtain ⟨w, hw, hwe⟩ := exists_coordVector hK hU hKd hc₀ hc₀U (hG.mono inter_subset_left)
    fun t ht => (hGp t ht.1).trans (hΓc 0 h00 t ht)
  set v : ℝ → E := fun t => derivWithin c₀ J t
  have hv : ContDiffOn ℝ ∞ v J := hc₀.derivWithin hJu (m := ∞) (by simp)
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ J,
      derivWithin (fun s => c (u, s)) (Icc 0 1) t = derivWithin (fun s => c (u, s)) J t :=
    fun u _ t ht => (derivWithin_inter (isOpen_Ioo.mem_nhds ht.2)).symm
  have hℓv : ∀ t ∈ J, ℓ (v t) ≠ 0 := fun t ht => by
    have := hℓ 0 h00 t ht
    rwa [hderiv 0 h00 t ht] at this
  -- the velocities of the paths
  have hvel : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ J,
      (mfderivWithin 𝓘(ℝ) I (fun s => Γ (u, s)) (Icc 0 1) t (1 : ℝ) : V) =
        mfderivWithin 𝓘(ℝ, E) I K U (c (u, t)) (derivWithin (fun s => c (u, s)) J t) := by
    intro u hu t ht
    have hmem : ∀ᶠ s in 𝓝[Icc 0 1] t, s ∈ J :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht.2))
    have hd : DifferentiableWithinAt ℝ (fun s => c (u, s)) (Icc 0 1) t :=
      ((differentiableWithinAt_inter (isOpen_Ioo.mem_nhds ht.2)).1
        (((hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨hu, hs⟩) :
          ContDiffOn ℝ ∞ (fun s => c (u, s)) J).differentiableOn (by simp) t ht))
    rw [mfderivWithin_comp_coords hK (uniqueDiffOn_Icc zero_lt_one t ht.1) ht.1
      (hmem.mono fun s hs => hcU ⟨hu, hs⟩) hd (hmem.mono fun s hs => hΓc u hu s hs)]
    exact congrArg _ (hderiv u hu t ht)
  have hind₀ : ∀ t ∈ J, LinearIndependent ℝ ![v t, w t] := fun t ht => by
    have h := hGi t ht.1
    rw [hvel 0 h00 t ht, ← hwe t ht] at h
    exact (linearIndependent_pair_push (hKd _ (hc₀U ht)) _ _).1 h
  -- first push into the kernel, then move
  obtain ⟨β, hβ, hβ1, hβ0⟩ : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t ∈ Icc k₀ k₁, β t = 1) ∧
      ∃ δ > 0, ∀ t, t < j₀ + δ ∨ j₁ - δ < t → β t = 0 := by
    refine ⟨fun t => Real.smoothTransition (3 * (t - j₀) / (k₀ - j₀) - 2) *
      Real.smoothTransition (3 * (j₁ - t) / (j₁ - k₁) - 2),
      (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop)), fun t ht => ?_,
      min ((k₀ - j₀) / 3) ((j₁ - k₁) / 3), lt_min (by linarith) (by linarith), fun t ht => ?_⟩
    · simp only
      rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
      · rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; linarith [ht.2]
      · rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; linarith [ht.1]
    · simp only
      rcases ht with h | h
      · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
        rw [sub_nonpos, div_le_iff₀ (by linarith)]
        linarith [min_le_left ((k₀ - j₀) / 3) ((j₁ - k₁) / 3)]
      · rw [mul_comm, Real.smoothTransition.zero_of_nonpos, zero_mul]
        rw [sub_nonpos, div_le_iff₀ (by linarith)]
        linarith [min_le_right ((k₀ - j₀) / 3) ((j₁ - k₁) / 3)]
  obtain ⟨δ, hδ, hβ0⟩ := hβ0
  set σ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u)
  set τ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hτm : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hphase : ∀ u, σ u = 1 ∨ τ u = 0 := fun u => by
    rcases le_or_gt (1 / 3 : ℝ) u with h | h
    · exact .inl (Real.smoothTransition.one_of_one_le (by linarith))
    · exact .inr (Real.smoothTransition.zero_of_nonpos (by linarith))
  let Z : ℝ × ℝ → E := fun p => w p.2 - (σ p.1 * β p.2 * (ℓ (w p.2) / ℓ (v p.2))) • v p.2
  let Φ : ℝ × ℝ → TangentBundle I M := fun p =>
    if p.2 ∈ Ioo j₀ j₁ then ⟨K (c (τ p.1, p.2)),
      mfderivWithin 𝓘(ℝ, E) I K U (c (τ p.1, p.2)) (Z p)⟩ else G p.2
  have hmaps : MapsTo (fun p : ℝ × ℝ => ((τ p.1, p.2) : ℝ × ℝ)) (univ ×ˢ J) (Icc 0 1 ×ˢ J) :=
    fun p hp => ⟨hτm p.1, hp.2⟩
  have hsm₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (fun p : ℝ × ℝ =>
      (⟨K (c (τ p.1, p.2)), mfderivWithin 𝓘(ℝ, E) I K U (c (τ p.1, p.2)) (Z p)⟩ :
        TangentBundle I M)) (univ ×ˢ J) := by
    refine contMDiffOn_push hK hU (hc.comp
      ((hτ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn hmaps)
      (fun p hp => hcU (hmaps hp)) ?_
    have hw' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => w p.2) (univ ×ˢ J) :=
      hw.comp contDiff_snd.contDiffOn fun p hp => hp.2
    have hv' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => v p.2) (univ ×ˢ J) :=
      hv.comp contDiff_snd.contDiffOn fun p hp => hp.2
    exact hw'.sub ((((hσ.comp contDiff_fst).mul (hβ.comp contDiff_snd)).contDiffOn.mul
      ((ℓ.contDiff.comp_contDiffOn hw').div (ℓ.contDiff.comp_contDiffOn hv')
        fun p hp => hℓv _ hp.2)).smul hv')
  -- near the ends of `J` the field rests
  have hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ J, t < min (j₀ + δ) k₀ ∨ max (j₁ - δ) k₁ < t →
      (⟨K (c (τ u, t)), mfderivWithin 𝓘(ℝ, E) I K U (c (τ u, t)) (Z (u, t))⟩ :
        TangentBundle I M) = G t := by
    intro u hu t ht h
    have hb : β t = 0 := hβ0 t (h.imp (fun h => h.trans_le (min_le_left _ _))
      fun h => (le_max_left _ _).trans_lt h)
    have hn : t ∉ Icc k₀ k₁ := fun hm => h.elim
      (fun h => (h.trans_le (min_le_right _ _)).not_ge hm.1)
      fun h => ((le_max_right _ _).trans_lt h).not_ge hm.2
    rw [hcrest _ (hτm u) t ht hn, show Z (u, t) = w t by simp [Z, hb]]
    refine TotalSpace.ext ((hΓc 0 h00 t ht).symm.trans (hGp t ht.1).symm) (heq_of_eq ?_)
    exact hwe t ht
  refine ⟨τ, Φ, hτ, hτm, Real.smoothTransition.zero_of_nonpos (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), ?_, fun t ht => ?_, fun u hu t ht => ?_,
    fun u hu t ht => ?_, fun u hu t ht h => if_neg h, fun t ht q hq hqe u hu => ?_⟩
  · intro p hp
    by_cases hmid : p.2 ∈ Ioo j₀ j₁
    · have hn : univ ×ˢ J ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] p :=
        mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((isOpen_Ioo.preimage continuous_snd).mem_nhds hmid)))
          fun z hz => ⟨trivial, hz.1.2, hz.2⟩
      refine ((hsm₁ p ⟨trivial, hp.2, hmid⟩).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq ?_
        (if_pos hmid)
      filter_upwards [hn] with z hz
      exact if_pos hz.2.2
    · have hev : ∀ᶠ z : ℝ × ℝ in 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] p, Φ z = G z.2 := by
        have hopen : {z : ℝ × ℝ | z.2 < min (j₀ + δ) k₀ ∨ max (j₁ - δ) k₁ < z.2} ∈ 𝓝 p := by
          refine ((isOpen_lt continuous_snd continuous_const).union
            (isOpen_lt continuous_const continuous_snd)).mem_nhds ?_
          simp only [mem_Ioo, not_and_or, not_lt] at hmid
          show p.2 < _ ∨ _ < p.2
          rcases hmid with h | h
          · exact .inl (lt_min (by linarith) (by linarith))
          · exact .inr (max_lt (by linarith) (by linarith))
        filter_upwards [mem_nhdsWithin_of_mem_nhds hopen, self_mem_nhdsWithin] with z hz hz'
        by_cases hm : z.2 ∈ Ioo j₀ j₁
        · exact (if_pos hm).trans (hfix z.1 hz'.1 z.2 ⟨hz'.2, hm⟩ hz)
        · exact if_neg hm
      exact ((hG p.2 hp.2).comp p (contDiff_snd.contMDiff _).contMDiffWithinAt fun z hz => hz.2)
        |>.congr_of_eventuallyEq hev (if_neg hmid)
  · by_cases hm : t ∈ Ioo j₀ j₁
    · have hτ0 : τ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      have hσ0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      refine (if_pos hm).trans ?_
      simp only [Z, hσ0, zero_mul, zero_smul, sub_zero]
      rw [show τ ((0 : ℝ), t).1 = 0 from hτ0]
      refine TotalSpace.ext ((hΓc 0 h00 t ⟨ht, hm⟩).symm.trans (hGp t ht).symm) (heq_of_eq ?_)
      exact hwe t ⟨ht, hm⟩
    · exact if_neg hm
  · by_cases hm : t ∈ Ioo j₀ j₁
    · rw [show Φ (u, t) = _ from if_pos hm]
      exact (hΓc _ (hτm u) t ⟨ht, hm⟩).symm
    · rw [show Φ (u, t) = _ from if_neg hm, hGp t ht,
        hrest _ (hτm u) t ht fun h => hm ⟨hj.trans_le h.1, h.2.trans_lt hj'⟩]
  · by_cases hm : t ∈ Ioo j₀ j₁
    · rw [show Φ (u, t) = _ from if_pos hm, hvel _ (hτm u) t ⟨ht, hm⟩]
      refine (linearIndependent_pair_push (hKd _ (hcU ⟨hτm u, ht, hm⟩)) _ _).2 ?_
      have hℓ' : ℓ (derivWithin (fun s => c (τ u, s)) J t) ≠ 0 := by
        have := hℓ _ (hτm u) t ⟨ht, hm⟩
        rwa [hderiv _ (hτm u) t ⟨ht, hm⟩] at this
      refine linearIndependent_pair_sub (hind₀ t ⟨ht, hm⟩) (hℓv t ⟨ht, hm⟩) hℓ' ?_
      by_cases hk' : t ∈ Icc k₀ k₁
      · rcases hphase u with h | h
        · exact .inr (by simp [h, hβ1 t hk'])
        · exact .inl (by rw [h])
      · left
        refine Filter.EventuallyEq.derivWithin_eq ?_ (hcrest _ (hτm u) t ⟨ht, hm⟩ hk')
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds hk')] with s hs hs'
        exact hcrest _ (hτm u) s hs hs'
    · rw [show Φ (u, t) = _ from if_neg hm]
      have hne : t ∉ Icc k₀ k₁ := fun h => hm ⟨hj.trans_le h.1, h.2.trans_lt hj'⟩
      have hcong : mfderivWithin 𝓘(ℝ) I (fun s => Γ (τ u, s)) (Icc 0 1) t =
          mfderivWithin 𝓘(ℝ) I (fun s => Γ (0, s)) (Icc 0 1) t := by
        refine Filter.EventuallyEq.mfderivWithin_eq ?_ (hrest _ (hτm u) t ht hne)
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds hne)] with s hs hs'
        exact hrest _ (hτm u) s hs hs'
      rw [hcong]
      exact hGi t ht
  · have hm : t ∈ Ioo j₀ j₁ := ⟨hj.trans_le ht.2.1, ht.2.2.trans_lt hj'⟩
    have hqw : w t = q := (hKd _ (hc₀U ⟨ht.1, hm⟩)).1 ((hwe t ⟨ht.1, hm⟩).trans hqe.symm)
    refine (if_pos hm).trans ?_
    simp [Z, hqw, hq]

end Skein.MarkedBridge
