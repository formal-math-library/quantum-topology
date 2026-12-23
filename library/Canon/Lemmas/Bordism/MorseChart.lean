/-
Morse charts at the critical points of an adapted Morse function on a two-dimensional bordism.
-/
import Canon.Lemmas.Bordism.MorseFunction
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.Manifold.Morse.Basic
import Canon.Lemmas.Analysis.MorseLemma
import Canon.Lemmas.Manifold.Orientation.Descent
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Morse charts on a bordism

Let `f` be an adapted Morse function on a two-dimensional bordism `W`
(`BordismB.IsMorseOn W f a b`).  This file transfers the Morse lemma of the plane to `W`.

## Main definitions

* `Manifold.interiorChartAt I p`: the preferred chart at `p`, restricted to the points sent to
  the interior of the range of the model, as an open partial homeomorphism to the model vector
  space.

## Main results

* `Manifold.isClosed_setOf_isCriticalPoint`: the critical points of a `C¹` function form a
  closed set.
* `Manifold.not_isCriticalPoint_of_comp_eventuallyEq`: a function which is an affine function of
  the collar coordinate, with non-zero slope, has no critical point in the collar.
* `BordismB.IsMorseOn.not_mem_boundary_of_mem_criticalSet`: critical points are interior points.
* `BordismB.IsMorseOn.exists_morseChart`: around a critical point `p` there is an
  orientation-preserving smooth chart onto a round disc of the complex plane, centred at the
  image of `p`, in which `f = f p + ε₁ x ^ 2 + ε₂ y ^ 2` with signs `ε₁ ≤ ε₂`.
* `BordismB.IsMorseOn.finite_criticalSet`: there are finitely many critical points.
* `PlanarDomain.preservesAt_neg_conj`: complex conjugation reverses the orientation of the plane.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The set of critical points of a real function of class `C¹` on a manifold is closed. -/
theorem isClosed_setOf_isCriticalPoint {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    IsClosed {x | IsCriticalPoint I f x} := by
  have hcont : Continuous fun p : TangentBundle I M => (tangentMap I 𝓘(ℝ, ℝ) f p).2 := by
    have h1 := hf.continuous_tangentMap le_rfl
    have h2 : Continuous fun q : TangentBundle 𝓘(ℝ, ℝ) ℝ => q.2 :=
      continuous_snd.comp (tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℝ))).continuous
    exact h2.comp h1
  have hopen : IsOpen {p : TangentBundle I M | (tangentMap I 𝓘(ℝ, ℝ) f p).2 ≠ 0} :=
    isOpen_ne_fun hcont continuous_const
  have himg := (FiberBundle.isOpenMap_proj E (TangentSpace I (M := M))) _ hopen
  have hset : {x | IsCriticalPoint I f x}ᶜ =
      Bundle.TotalSpace.proj '' {p : TangentBundle I M | (tangentMap I 𝓘(ℝ, ℝ) f p).2 ≠ 0} := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mem_image, IsCriticalPoint, not_and]
    constructor
    · intro hx
      have h0 : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := hx (hf.mdifferentiableAt one_ne_zero)
      obtain ⟨v, hv⟩ : ∃ v, mfderiv I 𝓘(ℝ, ℝ) f x v ≠ 0 := by
        by_contra hcon
        exact h0 (ContinuousLinearMap.ext fun v => not_not.1 fun hv => hcon ⟨v, hv⟩)
      exact ⟨⟨x, v⟩, hv, rfl⟩
    · rintro ⟨⟨y, v⟩, hv, rfl⟩ _ h0
      apply hv
      change mfderiv I 𝓘(ℝ, ℝ) f y v = 0
      rw [h0]
      rfl
  rw [← isOpen_compl_iff, hset]
  exact himg

end Closed

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- A real function which, read through a differentiable map `c` of a product with the half
line, is an affine function `a + σ t` of the coordinate `t` of the half line with `σ ≠ 0`, has no
critical point at the points `c q`. -/
theorem not_isCriticalPoint_of_comp_eventuallyEq {c : EuclideanHalfSpace 1 × N → M}
    {f : M → ℝ} {a σ : ℝ} (hσ : σ ≠ 0) {q : EuclideanHalfSpace 1 × N}
    (hc : MDifferentiableAt ((𝓡∂ 1).prod J) I c q)
    (hfc : f ∘ c =ᶠ[𝓝 q] fun q' => a + σ * halfLineCoord q'.1) :
    ¬ IsCriticalPoint I f (c q) := by
  rintro ⟨hd, h0⟩
  have h1 : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) (f ∘ c) q
      ((mfderiv I 𝓘(ℝ, ℝ) f (c q)).comp (mfderiv ((𝓡∂ 1).prod J) I c q)) :=
    hd.hasMFDerivAt.comp q hc.hasMFDerivAt
  have h2 : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ)
      (fun q' : EuclideanHalfSpace 1 × N => a + σ * halfLineCoord q'.1) q
      ((σ • ContinuousLinearMap.id ℝ ℝ).comp
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) F))) := by
    have h3 : HasFDerivAt (fun t : ℝ => a + σ * t) (σ • ContinuousLinearMap.id ℝ ℝ)
        (halfLineCoord q.1) := ((hasFDerivAt_id _).const_smul σ).const_add a
    have h3' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a + σ * t) (halfLineCoord q.1)
        (σ • ContinuousLinearMap.id ℝ ℝ) := h3.hasMFDerivAt
    have h6 : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ)
        (fun q' : EuclideanHalfSpace 1 × N => halfLineCoord q'.1) q
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) F)) :=
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasMFDerivAt.comp q.1
        (𝓡∂ 1).hasMFDerivAt).comp q (hasMFDerivAt_fst (x := q))
    have h8 := h3'.comp q h6
    exact h8
  have h4 := (h1.congr_of_eventuallyEq hfc.symm).mfderiv.symm.trans h2.mfderiv
  rw [h0] at h4
  have h5 := DFunLike.congr_fun h4 ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : F)))
  have h7 : ((σ • ContinuousLinearMap.id ℝ ℝ).comp
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) F)))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : F)) = σ := by
    simp
  have h9 : (0 : ℝ) = σ := by
    rw [← h7]
    exact Eq.trans rfl h5
  exact hσ h9.symm

end Collar

section InteriorChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The preferred chart at `p`, restricted to the points which it sends to the interior of the
range of the model: an open partial homeomorphism from the manifold to the model vector
space. -/
def interiorChartAt (p : M) : OpenPartialHomeomorph M E where
  toFun := extChartAt I p
  invFun := (extChartAt I p).symm
  source := (extChartAt I p).source ∩ extChartAt I p ⁻¹' interior (range I)
  target := (extChartAt I p).target ∩ interior (range I)
  map_source' := fun x hx => ⟨(extChartAt I p).map_source hx.1, hx.2⟩
  map_target' := fun y hy => ⟨(extChartAt I p).map_target hy.1, by
    rw [mem_preimage, (extChartAt I p).right_inv hy.1]
    exact hy.2⟩
  left_inv' := fun x hx => (extChartAt I p).left_inv hx.1
  right_inv' := fun y hy => (extChartAt I p).right_inv hy.1
  open_source := (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
    isOpen_interior
  open_target := by
    have h : (extChartAt I p).target ∩ interior (range I) =
        I.symm ⁻¹' (chartAt H p).target ∩ interior (range I) := by
      rw [extChartAt_target, inter_assoc, inter_eq_self_of_subset_right interior_subset]
    rw [h]
    exact (I.continuous_symm.isOpen_preimage _ (chartAt H p).open_target).inter isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt p).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm p).mono inter_subset_left

variable {I}

theorem mem_interiorChartAt_source {p x : M} :
    x ∈ (interiorChartAt I p).source ↔
      x ∈ (extChartAt I p).source ∧ extChartAt I p x ∈ interior (range I) :=
  Iff.rfl

/-- An interior point lies in the source of the interior chart at that point. -/
theorem mem_interiorChartAt_source_self {p : M} (hp : I.IsInteriorPoint p) :
    p ∈ (interiorChartAt I p).source :=
  ⟨mem_extChartAt_source p, hp⟩

/-- The points of the source of an interior chart are interior points. -/
theorem isInteriorPoint_of_mem_interiorChartAt_source {n : WithTop ℕ∞} [IsManifold I n M]
    (hn : n ≠ 0) {p x : M} (hx : x ∈ (interiorChartAt I p).source) : I.IsInteriorPoint x := by
  refine (I.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H p)
    (by simpa using hx.1)).2 ?_
  exact mem_interior.2 ⟨(interiorChartAt I p).target, inter_subset_left,
    (interiorChartAt I p).open_target, (interiorChartAt I p).map_source hx⟩

end InteriorChart

section LocalDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- An open partial homeomorphism which is smooth on its source, with smooth inverse on its
target, is a local diffeomorphism at every point of its source. -/
theorem isLocalDiffeomorphAt_of_contMDiffOn {n : WithTop ℕ∞} {χ : OpenPartialHomeomorph M M'}
    (h1 : ContMDiffOn I I' n χ χ.source) (h2 : ContMDiffOn I' I n χ.symm χ.target) {x : M}
    (hx : x ∈ χ.source) : IsLocalDiffeomorphAt I I' n χ x :=
  ⟨{ toPartialEquiv := χ.toPartialEquiv
     open_source := χ.open_source
     open_target := χ.open_target
     contMDiffOn_toFun := h1
     contMDiffOn_invFun := h2 }, hx, fun _ _ => rfl⟩

end LocalDiffeomorph

end Manifold

namespace PlanarDomain

/-- Complex conjugation reverses the standard orientation of the plane. -/
theorem preservesAt_neg_conj (z : ℂ) :
    planeOrientation.PreservesAt (-planeOrientation) (starRingEnd ℂ) z := by
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
    (D := (Complex.conjCLE : ℂ →L[ℝ] ℂ)) ?_ ?_
  · rw [mfderiv_eq_fderiv]
    exact Complex.conjCLE.fderiv
  · have h : ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := rfl
    rw [h, Complex.det_conjLIE]
    norm_num

end PlanarDomain

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- An adapted Morse function has no critical point in the collar of the incoming end, near the
boundary. -/
theorem IsMorseOn.exists_inCollar_notMem_criticalSet {W : BordismB M N} {f : W.carrier → ℝ}
    {a b : ℝ} (h : IsMorseOn W f a b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
      W.inCollar q ∉ criticalSet W f := by
  obtain ⟨ε, hε, hf⟩ := h.inCollar
  refine ⟨ε, hε, fun q hq => ?_⟩
  refine Manifold.not_isCriticalPoint_of_comp_eventuallyEq (a := a) (σ := 1) one_ne_zero
    ((W.isLocalDiffeomorph_inCollar q).contMDiffAt.mdifferentiableAt (by simp)) ?_
  have hopen : IsOpen {q' : EuclideanHalfSpace 1 × M.carrier | Manifold.halfLineCoord q'.1 < ε} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  filter_upwards [hopen.mem_nhds hq] with q' hq'
  rw [Function.comp_apply, hf q' hq', one_mul]
  rfl

/-- An adapted Morse function has no critical point in the collar of the outgoing end, near the
boundary. -/
theorem IsMorseOn.exists_outCollar_notMem_criticalSet {W : BordismB M N} {f : W.carrier → ℝ}
    {a b : ℝ} (h : IsMorseOn W f a b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × N.carrier, q.1.1 0 < ε →
      W.outCollar q ∉ criticalSet W f := by
  obtain ⟨ε, hε, hf⟩ := h.outCollar
  refine ⟨ε, hε, fun q hq => ?_⟩
  refine Manifold.not_isCriticalPoint_of_comp_eventuallyEq (a := b) (σ := -1)
    (neg_ne_zero.2 one_ne_zero)
    ((W.isLocalDiffeomorph_outCollar q).contMDiffAt.mdifferentiableAt (by simp)) ?_
  have hopen : IsOpen {q' : EuclideanHalfSpace 1 × N.carrier | Manifold.halfLineCoord q'.1 < ε} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  filter_upwards [hopen.mem_nhds hq] with q' hq'
  rw [Function.comp_apply, hf q' hq', neg_one_mul, ← sub_eq_add_neg]
  rfl

/-- The critical points of an adapted Morse function on a bordism are interior points. -/
theorem IsMorseOn.not_mem_boundary_of_mem_criticalSet {W : BordismB M N} {f : W.carrier → ℝ}
    {a b : ℝ} (h : IsMorseOn W f a b) {p : W.carrier} (hp : p ∈ criticalSet W f) :
    p ∉ (𝓡∂ 2).boundary W.carrier := by
  intro hb
  rw [W.boundary_eq] at hb
  rcases hb with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨ε, hε, hcrit⟩ := h.exists_inCollar_notMem_criticalSet
    exact hcrit q (by rw [show q.1.1 0 = 0 from hq]; exact hε) hp
  · obtain ⟨ε, hε, hcrit⟩ := h.exists_outCollar_notMem_criticalSet
    exact hcrit q (by rw [show q.1.1 0 = 0 from hq]; exact hε) hp

/-- The Morse chart at a critical point, without the statement on orientations. -/
theorem IsMorseOn.exists_morseChart_aux {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : IsMorseOn W f a b) {p : W.carrier} (hp : p ∈ criticalSet W f) :
    ∃ (χ : OpenPartialHomeomorph W.carrier ℂ) (ε₁ ε₂ r : ℝ), p ∈ χ.source ∧ χ p = 0 ∧ 0 < r ∧
      χ.target = Metric.ball (0 : ℂ) r ∧ (∀ x ∈ χ.source, x ∉ (𝓡∂ 2).boundary W.carrier) ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ χ.symm χ.target ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧
      (ε₂ = 1 ∨ ε₂ = -1) ∧ ε₁ ≤ ε₂ ∧
      ∀ z ∈ χ.target, f (χ.symm z) = f p + ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2 := by
  have hpint : (𝓡∂ 2).IsInteriorPoint p := by
    have h1 := h.not_mem_boundary_of_mem_criticalSet hp
    rw [← ModelWithCorners.compl_interior] at h1
    exact not_not.1 h1
  set ψ : OpenPartialHomeomorph W.carrier (EuclideanSpace ℝ (Fin 2)) :=
    Manifold.interiorChartAt (𝓡∂ 2) p with hψ
  have hpψ : p ∈ ψ.source := Manifold.mem_interiorChartAt_source_self hpint
  set y₀ : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) p p with hy₀
  have hy₀ψ : y₀ ∈ ψ.target := ψ.map_source hpψ
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := f ∘ (extChartAt (𝓡∂ 2) p).symm with hg
  have hgsmooth : ∀ y ∈ ψ.target, ContDiffAt ℝ ∞ g y := by
    intro y hy
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
        (extChartAt (𝓡∂ 2) p).symm y :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt
        (mem_of_superset (ψ.open_target.mem_nhds hy) inter_subset_left)
    exact (h.contMDiff.contMDiffAt.comp y h1).contDiffAt
  have hg_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ g y := by
    filter_upwards [ψ.open_target.mem_nhds hy₀ψ] with y hy using hgsmooth y hy
  have hnd := (Manifold.isNondegenerateCriticalPoint_iff_of_eventuallyEq (I := 𝓡∂ 2) (f := f)
    (x := p) (g := g) hpint ((hgsmooth y₀ hy₀ψ).of_le (WithTop.coe_le_coe.2 le_top))
    EventuallyEq.rfl).1
    (h.nondegenerate p hp)
  obtain ⟨φ, ε₁, ε₂, hy₀φ, hφ0, hφs, hφt, hε₁, hε₂, hle, hnormal⟩ :=
    MorseLemma.exists_chart hg_ev hnd.1 hnd.2
  set Lh : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph with hLh
  set χ₀ : OpenPartialHomeomorph W.carrier ℂ := (ψ.trans φ).transHomeomorph Lh with hχ₀
  have hχ₀p : χ₀ p = 0 := by
    change Lh (φ y₀) = 0
    rw [hφ0]
    exact map_zero Complex.equivRealProdCLM.symm
  have hpχ₀ : p ∈ χ₀.source := ⟨hpψ, hy₀φ⟩
  have h0 : (0 : ℂ) ∈ χ₀.target := by
    rw [← hχ₀p]
    exact χ₀.map_source hpχ₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 χ₀.open_target 0 h0
  set χ : OpenPartialHomeomorph W.carrier ℂ :=
    (χ₀.symm.restrOpen (Metric.ball 0 r) Metric.isOpen_ball).symm with hχ
  have htgt : χ.target = Metric.ball 0 r := inter_eq_right.2 hball
  have hsrc : ∀ x ∈ χ.source, x ∈ ψ.source ∧ ψ x ∈ φ.source := fun x hx => hx.1
  have hsymm : ∀ z ∈ χ.target, Lh.symm z ∈ φ.target ∧ φ.symm (Lh.symm z) ∈ ψ.target :=
    fun z hz => hz.1
  refine ⟨χ, ε₁, ε₂, r, ⟨hpχ₀, ?_⟩, hχ₀p, hr, htgt, ?_, ?_, ?_, hε₁, hε₂, hle, ?_⟩
  · change χ₀ p ∈ Metric.ball (0 : ℂ) r
    rw [hχ₀p]
    exact Metric.mem_ball_self hr
  · intro x hx
    have h1 := Manifold.isInteriorPoint_of_mem_interiorChartAt_source (n := ∞) (by simp)
      (hsrc x hx).1
    rw [← ModelWithCorners.compl_interior]
    exact fun h2 => h2 h1
  · have h1 : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (extChartAt (𝓡∂ 2) p)
        χ.source :=
      contMDiffOn_extChartAt.mono fun x hx => by simpa using (hsrc x hx).1.1
    have h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ) ∞ φ φ.source :=
      hφs.contMDiffOn
    have h3 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ Lh :=
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.contMDiff
    exact h3.comp_contMDiffOn (h2.comp h1 fun x hx => (hsrc x hx).2)
  · have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (extChartAt (𝓡∂ 2) p).symm
        ψ.target :=
      (contMDiffOn_extChartAt_symm p).mono inter_subset_left
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ φ.symm φ.target :=
      hφt.contMDiffOn
    have h3 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ Lh.symm :=
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.contMDiff
    exact h1.comp (h2.comp h3.contMDiffOn fun z hz => (hsymm z hz).1)
      fun z hz => (hsymm z hz).2
  · intro z hz
    have h1 := hnormal (Lh.symm z) (hsymm z hz).1
    have h2 : g y₀ = f p := by
      rw [hg, Function.comp_apply, hy₀, (extChartAt (𝓡∂ 2) p).left_inv (mem_extChartAt_source p)]
    rw [h2] at h1
    exact h1

/-- **Morse charts.**  Around a critical point `p` of an adapted Morse function `f` on a
two-dimensional bordism there is an orientation-preserving smooth chart `χ`, defined on a set of
interior points and onto a round disc of the complex plane centred at `χ p = 0`, in which
`f = f p + ε₁ x ^ 2 + ε₂ y ^ 2` with signs `ε₁ ≤ ε₂`. -/
theorem IsMorseOn.exists_morseChart {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : IsMorseOn W f a b) {p : W.carrier} (hp : p ∈ criticalSet W f) :
    ∃ (χ : OpenPartialHomeomorph W.carrier ℂ) (ε₁ ε₂ r : ℝ), p ∈ χ.source ∧ χ p = 0 ∧ 0 < r ∧
      χ.target = Metric.ball (0 : ℂ) r ∧ (∀ x ∈ χ.source, x ∉ (𝓡∂ 2).boundary W.carrier) ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ χ.symm χ.target ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧
      (ε₂ = 1 ∨ ε₂ = -1) ∧ ε₁ ≤ ε₂ ∧
      (∀ z ∈ χ.target, f (χ.symm z) = f p + ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2) ∧
      ∀ x ∈ χ.source, W.orientation.PreservesAt PlanarDomain.planeOrientation χ x := by
  obtain ⟨χ, ε₁, ε₂, r, hpχ, hχp, hr, htgt, hint, hsm, hsm', hε₁, hε₂, hle, hnormal⟩ :=
    h.exists_morseChart_aux hp
  have hld : ∀ x ∈ χ.source, IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ χ x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_contMDiffOn hsm hsm' hx
  have hconn : IsPreconnected χ.source := by
    have h1 : χ.source = χ.symm '' χ.target := χ.symm.image_source_eq_target.symm
    rw [h1]
    refine IsPreconnected.image ?_ _ χ.symm.continuousOn
    rw [htgt]
    exact (convex_ball (0 : ℂ) r).isPreconnected
  rcases Manifold.Orientation.preservesAt_or_neg W.orientation PlanarDomain.planeOrientation
    ((hld p hpχ).mfderivToContinuousLinearEquiv (by simp)).bijective with hpres | hrev
  · exact ⟨χ, ε₁, ε₂, r, hpχ, hχp, hr, htgt, hint, hsm, hsm', hε₁, hε₂, hle, hnormal,
      fun x hx => hpres.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hconn hld
        hpχ hx⟩
  · have hrev' : ∀ x ∈ χ.source,
        W.orientation.PreservesAt (-PlanarDomain.planeOrientation) χ x := fun x hx =>
      hrev.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hconn hld hpχ hx
    have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (starRingEnd ℂ) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contMDiff
    refine ⟨χ.transHomeomorph Complex.conjCLE.toHomeomorph, ε₁, ε₂, r, hpχ, ?_, hr, ?_, hint,
      ?_, ?_, hε₁, hε₂, hle, ?_, ?_⟩
    · change (starRingEnd ℂ) (χ p) = 0
      rw [hχp, map_zero]
    · change Complex.conjCLE.toHomeomorph.symm ⁻¹' χ.target = Metric.ball (0 : ℂ) r
      rw [htgt]
      ext z
      change (starRingEnd ℂ) z ∈ Metric.ball (0 : ℂ) r ↔ z ∈ Metric.ball (0 : ℂ) r
      rw [mem_ball_zero_iff, mem_ball_zero_iff, Complex.norm_conj]
    · exact hc.comp_contMDiffOn hsm
    · exact hsm'.comp hc.contMDiffOn fun z hz => hz
    · intro z hz
      have h1 := hnormal ((starRingEnd ℂ) z) hz
      rw [Complex.conj_re, Complex.conj_im, neg_sq] at h1
      exact h1
    · intro x hx
      exact (PlanarDomain.preservesAt_neg_conj (χ x)).of_neg_right.comp (hrev' x hx)
        (hc.mdifferentiableAt (by simp))
        ((hsm.contMDiffAt (χ.open_source.mem_nhds hx)).mdifferentiableAt (by simp))

/-- An adapted Morse function on a bordism has finitely many critical points. -/
theorem IsMorseOn.finite_criticalSet {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : IsMorseOn W f a b) : (criticalSet W f).Finite := by
  have hclosed : IsClosed (criticalSet W f) :=
    Manifold.isClosed_setOf_isCriticalPoint (h.contMDiff.of_le (by simp))
  refine hclosed.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp => ?_)
  obtain ⟨χ, ε₁, ε₂, r, hpχ, hχp, hr, htgt, hint, hsm, hsm', hε₁, hε₂, hle, hnormal, hor⟩ :=
    h.exists_morseChart hp
  refine ⟨χ.source, χ.open_source, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxc⟩
    have hχx : χ x = 0 := by
      have hEq : f =ᶠ[𝓝 x] (fun z : ℂ => f p + ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2) ∘ χ := by
        filter_upwards [χ.open_source.mem_nhds hx] with x' hx'
        have h1 := hnormal (χ x') (χ.map_source hx')
        rw [χ.left_inv hx'] at h1
        exact h1
      have hqd : HasFDerivAt (fun z : ℂ => f p + ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2)
          ((2 * ε₁ * (χ x).re) • Complex.reCLM + (2 * ε₂ * (χ x).im) • Complex.imCLM) (χ x) := by
        have h1 : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM (χ x) :=
          Complex.reCLM.hasFDerivAt
        have h2 : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM (χ x) :=
          Complex.imCLM.hasFDerivAt
        have h3 := (((h1.pow 2).const_mul ε₁).const_add (f p)).add ((h2.pow 2).const_mul ε₂)
        refine h3.congr_fderiv ?_
        ext
        simp
        ring
      have hχd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) χ x :=
        (hsm.contMDiffAt (χ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
      have hcomp : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ)
          ((fun z : ℂ => f p + ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2) ∘ χ) x =
          (fderiv ℝ (fun z : ℂ => f p + ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2) (χ x)).comp
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) χ x) := by
        rw [mfderiv_comp x hqd.differentiableAt.mdifferentiableAt hχd, mfderiv_eq_fderiv]
        rfl
      have hzero : ∀ w : ℂ,
          fderiv ℝ (fun z : ℂ => f p + ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2) (χ x) w = 0 := by
        obtain ⟨A, hA, -⟩ := hor x hx
        intro w
        have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ)
            ((fun z : ℂ => f p + ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2) ∘ χ) x = 0 := by
          rw [← hEq.mfderiv_eq]
          exact hxc.2
        have h2 := DFunLike.congr_fun (hcomp.symm.trans h1) (A.symm w)
        have h3 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) χ x (A.symm w) = w := by
          rw [← hA]
          exact A.apply_symm_apply w
        have h4 : fderiv ℝ (fun z : ℂ => f p + ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2) (χ x)
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) χ x (A.symm w)) = 0 := h2
        exact (congrArg (fderiv ℝ (fun z : ℂ => f p + ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2) (χ x))
          h3.symm).trans h4
      rw [hqd.fderiv] at hzero
      have hre := hzero 1
      have him := hzero Complex.I
      have hε₁0 : ε₁ ≠ 0 := by rcases hε₁ with h | h <;> rw [h] <;> norm_num
      have hε₂0 : ε₂ ≠ 0 := by rcases hε₂ with h | h <;> rw [h] <;> norm_num
      simp at hre him
      exact Complex.ext (hre.resolve_left hε₁0) (him.resolve_left hε₂0)
    exact χ.injOn hx hpχ (hχx.trans hχp.symm)
  · rintro rfl
    exact ⟨hpχ, hp⟩

end BordismB
