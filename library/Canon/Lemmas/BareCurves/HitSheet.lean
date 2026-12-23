/-
Four-manifolds in six-space that leave a threefold along a part of their boundary.
-/
import Canon.Lemmas.BareCurves.HitCorner
import Canon.Lemmas.BareCurves.HitTube
import Canon.Lemmas.BareCurves.SmoothLimits
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardMap

/-!
# Four-manifolds that leave a threefold

## Main results

* `BareCurves.IsSheet`: the four-manifold leaves the threefold in given directions.
* `BareCurves.IsWall.isSheet`: a chain with two edges does so along both of them.
* `BareCurves.IsTube.eventually_exists_ray`: near the edge it is close to the half-lines in these
  directions.
* `BareCurves.IsSheet.preservesAt_stacked`: the distance from the threefold and the coordinates
  along it are coordinates of the four-manifold; they reverse the orientation.
-/

open Filter Function Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff InnerProductSpace

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {U : Opens R3} {j : U → Room}
  {N : U → R3 →L[ℝ] Room} {P : Set U} {D : U → R3} {e : U → W} {g : W → Room}
  {Θ : Room → R3 × R3} {O : Set Room}

variable (j N) in
/-- The four-manifold `g` leaves the threefold `j` along the part `e` of its boundary, at the points
of `P` in the directions `N D`. -/
structure IsSheet (P : Set U) (D : U → R3) (o : Manifold.Orientation (𝓡∂ 4) W) (e : U → W)
    (g : W → Room) : Prop where
  contMDiff : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Room) ∞ g
  contMDiff_edge : ContMDiff (𝓡 3) (𝓡∂ 4) 1 e
  injective : Injective e
  mem_boundary : ∀ m, e m ∈ (𝓡∂ 4).boundary W
  eventually_mem_range : ∀ m, ∀ᶠ w in 𝓝 (e m), w ∈ (𝓡∂ 4).boundary W → w ∈ range e
  injective_mfderiv : ∀ m, Injective (mfderiv (𝓡 3) (𝓡∂ 4) e m)
  exists_basis : ∀ m, ∃ c : Module.Basis (Fin 4) ℝ R4, c 0 0 < 0 ∧
    (∀ i : Fin 3, c i.succ = (show R3 →L[ℝ] R4 from mfderiv (𝓡 3) (𝓡∂ 4) e m)
      (EuclideanSpace.single i 1)) ∧
    o.toFun (e m) = (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation
  apply_edge : ∀ m, g (e m) = j m
  exists_ray : ∀ m ∈ P, ∃ ν : R4, Manifold.IsOutwardPointing (𝓡∂ 4) (e m) ν ∧
    (show Room from mfderiv (𝓡∂ 4) 𝓘(ℝ, Room) g (e m) ν) = -N m (D m)

/-- One of the two edges of a chain. -/
private theorem IsWall.isSheet_comp {V D : U → R3} {edge : U ⊕ U → W}
    (h : IsWall j N P V o edge g) {ι : U → U ⊕ U}
    (hι : ContMDiff (𝓡 3) (𝓡 3) 1 ι) (hi : IsOpenEmbedding ι)
    (hd : ∀ m, (show R3 →L[ℝ] R3 from mfderiv (𝓡 3) (𝓡 3) ι m) = .id ℝ R3)
    (he : ∀ m, Sum.elim id id (ι m) = m)
    (ho : ∀ m, (((Manifold.Orientation.euclidean 3).restrictOpens U).sum
      ((Manifold.Orientation.euclidean 3).restrictOpens U)).toFun (ι m) =
        (Manifold.Orientation.euclidean 3).toFun (m : R3))
    (hD : ∀ m, Sum.elim (fun m => -N m (V m)) (fun m => N m (V m)) (ι m) = -N m (D m)) :
    IsSheet j N P D o (edge ∘ ι) g := by
  obtain ⟨hes, hee, her, hei, hdim, hor⟩ := h.isBoundary
  have hd' : ∀ m, (show R3 →L[ℝ] R4 from mfderiv (𝓡 3) (𝓡∂ 4) (edge ∘ ι) m) =
      mfderiv (𝓡 3) (𝓡∂ 4) edge (ι m) := fun m => by
    have h1 := mfderiv_comp m (hes.mdifferentiable one_ne_zero (ι m))
      (hι.mdifferentiable one_ne_zero m)
    refine h1.trans ?_
    ext x
    exact congrArg (mfderiv (𝓡 3) (𝓡∂ 4) edge (ι m)) (DFunLike.congr_fun (hd m) x)
  have hb : ∀ m, edge m ∈ (𝓡∂ 4).boundary W := fun m => her ▸ mem_range_self m
  refine ⟨h.contMDiff, hes.comp hι, hee.injective.comp hi.injective, fun m => hb _, fun m => ?_,
    fun m => ?_, fun m => ?_, fun m => ?_, fun m hm => ?_⟩
  · have h1 := hi.isOpen_range.mem_nhds (mem_range_self m)
    rw [hee.isInducing.nhds_eq_comap] at h1
    obtain ⟨G, hG, hGι⟩ := h1
    filter_upwards [hG] with w hw hwb
    rw [← her] at hwb
    obtain ⟨m', rfl⟩ := hwb
    obtain ⟨m'', rfl⟩ := hGι hw
    exact ⟨m'', rfl⟩
  · exact (congrArg (fun L : R3 →L[ℝ] R4 => Injective L) (hd' m)).mpr (hei (ι m))
  · let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
    obtain ⟨c, hc, hcb⟩ := exists_outward_basis (hes.mdifferentiable one_ne_zero (ι m))
      BoundarylessManifold.isInteriorPoint (hb _) (hei (ι m)) hdim b
    have h1 := (hor (ι m) b c hc hcb).1 ((Module.Basis.orientation_reindex _ _).trans (ho m).symm)
    let c₁ : Module.Basis (Fin (Module.finrank ℝ R4)) ℝ R4 := c
    have hc₁ : ∀ i, (c₁.reindex (finCongr finrank_euclideanSpace_fin)) i =
        c₁ ((finCongr finrank_euclideanSpace_fin).symm i) := fun i => c₁.reindex_apply _ i
    refine ⟨c₁.reindex (finCongr finrank_euclideanSpace_fin), ?_, fun i => ?_, h1.symm.trans ?_⟩
    · rw [hc₁]
      exact ((isOutwardPointing_iff_apply_zero_neg _ _).1 hc).2
    · rw [hc₁, hd' m]
      refine (hcb (finCongr finrank_euclideanSpace_fin.symm i)).trans ?_
      exact congrArg (show R3 →L[ℝ] R4 from mfderiv (𝓡 3) (𝓡∂ 4) edge (ι m))
        (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex_apply _ _).trans (by simp))
    · refine congrArg (fun c : Module.Basis (Fin (Module.finrank ℝ R4)) ℝ R4 => c.orientation)
        (Module.Basis.eq_of_apply_eq fun i => ?_ : c₁ = _)
      rw [Module.Basis.reindex_apply, hc₁]
      rfl
  · exact (h.apply_edge _).trans (congrArg j (he m))
  · obtain ⟨ν, hν, hν'⟩ := h.exists_ray (ι m) ((he m).symm ▸ hm)
    exact ⟨ν, hν, hν'.trans (hD m)⟩

/-- **The two edges of a chain.** -/
theorem IsWall.isSheet {V : U → R3} {edge : U ⊕ U → W} (h : IsWall j N P V o edge g) :
    IsSheet j N P V o (edge ∘ Sum.inl) g ∧ IsSheet j N P (fun m => -V m) o (edge ∘ Sum.inr) g :=
  ⟨h.isSheet_comp ContMDiff.inl IsOpenEmbedding.inl
    (fun m => (hasMFDerivAt_inl (p := Sum.inl m)).mfderiv) (fun _ => rfl) (fun _ => rfl)
      fun _ => rfl,
  h.isSheet_comp ContMDiff.inr IsOpenEmbedding.inr
    (fun m => (hasMFDerivAt_inr (p := Sum.inr m)).mfderiv) (fun _ => rfl) (fun _ => rfl)
      fun m => by simp⟩

/-- A smaller part of the edge. -/
theorem IsSheet.mono (h : IsSheet j N P D o e g) {P' : Set U} (hP : P' ⊆ P) {D' : U → R3}
    (hD : ∀ m ∈ P', D' m = D m) : IsSheet j N P' D' o e g :=
  { h with exists_ray := fun m hm => hD m hm ▸ h.exists_ray m (hP hm) }

/-- The tangent vectors of the edge. -/
theorem IsSheet.exists_mfderiv_eq (h : IsSheet j N P D o e g) (m : U) {x : R4} (hx : x 0 = 0) :
    ∃ ζ : R3, (show R3 →L[ℝ] R4 from mfderiv (𝓡 3) (𝓡∂ 4) e m) ζ = x := by
  let A : R3 →L[ℝ] R4 := mfderiv (𝓡 3) (𝓡∂ 4) e m
  let Λ : R4 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 4)).toLinearMap
  have h1 (x : R3) : A x ∈ LinearMap.ker Λ :=
    mfderiv_apply_zero_eq_zero (h.contMDiff_edge.mdifferentiable one_ne_zero m)
      BoundarylessManifold.isInteriorPoint (h.mem_boundary m) x
  have h2 : Module.finrank ℝ R3 = Module.finrank ℝ (LinearMap.ker Λ) := by
    have h3 := Λ.finrank_range_add_finrank_ker
    have h4 : LinearMap.range Λ = ⊤ := LinearMap.range_eq_top.2 fun r =>
      ⟨EuclideanSpace.single 0 r, by simp [Λ]⟩
    rw [h4, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h3
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2
    (f := A.toLinearMap.codRestrict _ h1)).1
      (fun x y hxy => h.injective_mfderiv m (congrArg Subtype.val hxy)) ⟨x, hx⟩
  exact ⟨y, congrArg Subtype.val hy⟩

/-- The differential of the chain at its edge, in coordinates along the threefold. -/
theorem IsSheet.mfderiv_tube (h : IsSheet j N P D o e g) (hT : IsTube j N P Θ O) {m : U}
    (hm : m ∈ P) (hmO : j m ∈ O) :
    (∀ ζ : R3, (show R4 →L[ℝ] R3 × R3 from mfderiv (𝓡∂ 4) 𝓘(ℝ, R3 × R3) (Θ ∘ g) (e m))
      ((show R3 →L[ℝ] R4 from mfderiv (𝓡 3) (𝓡∂ 4) e m) ζ) = (ζ, 0)) ∧
    ∃ c > 0, ∀ x : R4, ((show R4 →L[ℝ] R3 × R3 from
      mfderiv (𝓡∂ 4) 𝓘(ℝ, R3 × R3) (Θ ∘ g) (e m)) x).2 = (c * x 0) • D m := by
  let A : R3 →L[ℝ] R4 := mfderiv (𝓡 3) (𝓡∂ 4) e m
  let G : R4 →L[ℝ] Room := mfderiv (𝓡∂ 4) 𝓘(ℝ, Room) g (e m)
  let L : R4 →L[ℝ] R3 × R3 := mfderiv (𝓡∂ 4) 𝓘(ℝ, R3 × R3) (Θ ∘ g) (e m)
  have hL : ∀ x, L x = fderiv ℝ Θ (j m) (G x) := fun x => by
    have h1 := mfderiv_comp (e m) (hT.contDiff.contMDiff.mdifferentiable (by simp) (g (e m)))
      (h.contMDiff.mdifferentiable (by simp) (e m))
    rw [mfderiv_eq_fderiv, h.apply_edge] at h1
    exact DFunLike.congr_fun h1 x
  have hA : ∀ ζ, L (A ζ) = (ζ, 0) := fun ζ => by
    have h1 := mfderiv_comp m (h.contMDiff.mdifferentiable (by simp) (e m))
      (h.contMDiff_edge.mdifferentiable one_ne_zero m)
    rw [show g ∘ e = j from funext h.apply_edge] at h1
    have h2 := hT.fderiv_core m hmO ζ 0
    rw [map_zero, add_zero, h1] at h2
    exact (hL _).trans h2
  refine ⟨hA, ?_⟩
  obtain ⟨ν, hν, hνg⟩ := h.exists_ray m hm
  have hν0 := ((isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
  refine ⟨-(ν 0)⁻¹, neg_pos.2 (inv_lt_zero.2 hν0), fun x => ?_⟩
  obtain ⟨ζ, hζ⟩ := h.exists_mfderiv_eq m (x := x - (x 0 / ν 0) • ν) (by simp [hν0.ne])
  have h1 : L ν = (0, -D m) := by
    have h2 := hT.fderiv_core m hmO 0 (-D m)
    rw [map_zero, zero_add, map_neg] at h2
    exact (hL ν).trans ((congrArg _ hνg).trans h2)
  have h2 : L x = (ζ, 0) + (x 0 / ν 0) • L ν := by
    rw [← hA ζ, ← map_smul, ← map_add]
    exact congrArg L (by rw [show A ζ = _ from hζ, sub_add_cancel])
  refine (congrArg Prod.snd h2).trans ?_
  rw [h1]
  simp only [Prod.smul_mk, Prod.mk_add_mk, zero_add, smul_neg, neg_mul, neg_smul, div_eq_inv_mul]

/-- The distance from the edge, for the product with a field. -/
theorem hasFDerivAt_inner_field {D₀ : R3 → R3} (hD₀ : ContDiff ℝ ∞ D₀) (m : R3) :
    HasFDerivAt (fun x : R3 × R3 => ⟪x.2, D₀ x.1⟫_ℝ)
      ((innerSL ℝ (D₀ m)).comp (.snd ℝ R3 R3)) (m, 0) := by
  have h1 : HasFDerivAt (fun x : R3 × R3 => D₀ x.1) _ (m, 0) :=
    HasFDerivAt.comp (f := Prod.fst) _ (hD₀.differentiable (by simp) m).hasFDerivAt hasFDerivAt_fst
  refine (hasFDerivAt_snd.inner ℝ h1).congr_fderiv ?_
  ext x
  · simp
  · simp [real_inner_comm]

/-- **Near the edge** the normal coordinates of the chain and its distance from the edge grow
proportionally. -/
theorem IsTube.eventually_exists_foot (hT : IsTube j N P Θ O) {g : ℝ → W → Room} {D : ℝ → U → R3}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Room) ∞ fun q : ℝ × W => g q.1 q.2)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsSheet j N P (D s) o e (g s)) {D₀ : R3 → R3}
    (hD₀ : ContDiff ℝ ∞ D₀) {m : U} (hm : m ∈ P) (hmO : j m ∈ O) (hD : D₀ m = D 0 m)
    (h0 : D 0 m ≠ 0) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ c > 0, ∃ c' > 0, ∀ ε > 0, ∀ᶠ x : ℝ × W in 𝓝[Icc 0 1] s₀ ×ˢ 𝓝 (e m), ∃ y : ℝ, 0 ≤ y ∧
      (y = 0 → x.2 ∈ (𝓡∂ 4).boundary W) ∧ ‖(Θ (g x.1 x.2)).2 - (y * c) • D s₀ m‖ ≤ ε * y ∧
        |⟪(Θ (g 0 x.2)).2, D₀ (Θ (g 0 x.2)).1⟫_ℝ - y * c'| ≤ ε * y := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨-, c, hc, hLc⟩ := (h s₀ hs₀).mfderiv_tube hT hm hmO
  obtain ⟨-, c₀, hc₀, hLc₀⟩ := (h 0 h01).mfderiv_tube hT hm hmO
  let B : R3 × R3 → ℝ := fun x => ⟪x.2, D₀ x.1⟫_ℝ
  have hB : ContDiff ℝ ∞ B := contDiff_snd.inner ℝ (hD₀.comp contDiff_fst)
  let f : ℝ → W → R3 × ℝ := fun s w => ((Θ (g s w)).2, B (Θ (g 0 w)))
  have hg0 : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Room) ∞ (g 0) := (h 0 h01).contMDiff
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, R3 × ℝ) ∞ fun q : ℝ × W => f q.1 q.2 :=
    ((contDiff_snd.comp hT.contDiff).contMDiff.comp hg).prodMk_space
      ((hB.comp hT.contDiff).contMDiff.comp (hg0.comp contMDiff_snd))
  have hfs : ∀ s, ContMDiff (𝓡∂ 4) 𝓘(ℝ, R3 × ℝ) ∞ (f s) := fun s =>
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 : TendsC1 (𝓡∂ 4) 𝓘(ℝ, R3 × ℝ) (𝓝[Icc 0 1] s₀) f (f s₀) univ :=
    tendsC1_of_contMDiffAt (fun w _ => (hf (s₀, w)).of_le (by simp)) nhdsWithin_le_nhds
  have h2 := h1.eventually_exists_foot isOpen_univ (fun s => (hfs s).contMDiffOn) (mem_univ (e m))
    ((h 0 h01).mem_boundary m) (P := fun q => q.2 ∈ (𝓡∂ 4).boundary W → f q.1 q.2 = 0)
  have h3 : ∀ᶠ q in 𝓝[Icc 0 1] s₀ ×ˢ 𝓝 (e m), q.2 ∈ (𝓡∂ 4).boundary W → f q.1 q.2 = 0 := by
    filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin,
      tendsto_snd.eventually ((h 0 h01).eventually_mem_range m),
      tendsto_snd.eventually (hg0.continuous.continuousAt.eventually_mem
        (hT.isOpen.mem_nhds ((h 0 h01).apply_edge m ▸ hmO)))] with q hq hq1 hq2 hq3
    obtain ⟨m', hm'⟩ := hq1 hq3
    rw [← hm', (h 0 h01).apply_edge] at hq2
    have h4 := hT.apply_core m' hq2
    show ((Θ (g q.1 q.2)).2, B (Θ (g 0 q.2))) = 0
    rw [← hm', (h 0 h01).apply_edge, (h _ hq).apply_edge, h4]
    exact Prod.ext rfl (inner_zero_left _)
  have h4 : (show R3 × ℝ from mfderiv (𝓡∂ 4) 𝓘(ℝ, R3 × ℝ) (f s₀) (e m)
      (EuclideanSpace.single 0 (1 : ℝ))) = (c • D s₀ m, c₀ * ⟪D 0 m, D 0 m⟫_ℝ) := by
    have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := ((hT.contDiff.contMDiff.comp
      (h s hs).contMDiff).mdifferentiable (by simp) (e m)).hasMFDerivAt
    have hB0 : HasFDerivAt B ((innerSL ℝ (D₀ m)).comp (.snd ℝ R3 R3)) ((Θ ∘ g 0) (e m)) := by
      rw [comp_apply, (h 0 h01).apply_edge, hT.apply_core m hmO]
      exact hasFDerivAt_inner_field hD₀ m
    have hf' := ((hfs s₀).mdifferentiable (by simp) (e m)).hasMFDerivAt
    have h5 := HasMFDerivAt.comp (e m) (ContinuousLinearMap.fst ℝ R3 ℝ).hasMFDerivAt hf'
    have h5' := HasMFDerivAt.comp (e m) (ContinuousLinearMap.snd ℝ R3 R3).hasMFDerivAt (hd s₀ hs₀)
    have h6 := HasMFDerivAt.comp (e m) (ContinuousLinearMap.snd ℝ R3 ℝ).hasMFDerivAt hf'
    have h6' := HasMFDerivAt.comp (e m) hB0.hasMFDerivAt (hd 0 h01)
    refine Prod.ext ((DFunLike.congr_fun (hasMFDerivAt_unique h5 h5') _).trans ((hLc _).trans ?_))
      ((DFunLike.congr_fun (hasMFDerivAt_unique h6 h6') _).trans ?_)
    · simp
    · refine (congrArg (innerSL ℝ (D₀ m)) (hLc₀ _)).trans ?_
      rw [hD]
      simp
  refine ⟨c, hc, c₀ * ⟪D 0 m, D 0 m⟫_ℝ, mul_pos hc₀ (real_inner_self_pos.2 h0), fun ε hε => ?_⟩
  filter_upwards [h2 h3 hε] with q ⟨b, hb, y, hy, hy0, hqb, hqy⟩
  rw [h4, hqb hb, sub_zero] at hqy
  refine ⟨y, hy, fun h => hy0 h ▸ hb, ?_, ?_⟩
  · refine le_trans ?_ ((norm_fst_le _).trans hqy)
    rw [mul_smul]
    rfl
  · refine le_trans ?_ ((norm_snd_le _).trans hqy)
    rfl

/-- **Near the edge** the chain and its model, moved into each other, leave the threefold in one
direction. -/
theorem IsTube.eventually_exists_ray (hT : IsTube j N P Θ O) {g : ℝ → W → Room} {D : ℝ → U → R3}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Room) ∞ fun q : ℝ × W => g q.1 q.2)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsSheet j N P (D s) o e (g s)) {D₀ : R3 → R3}
    (hD₀ : ContDiff ℝ ∞ D₀) {m : U} (hm : m ∈ P) (hmO : j m ∈ O) (hD : D₀ m = D 0 m)
    (h0 : D 0 m ≠ 0) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {Q : Type*} {l : Filter Q} {s u : Q → ℝ}
    {w : Q → W} {d : Q → R3} (hs : Tendsto s l (𝓝[Icc 0 1] s₀)) (hu : ∀ᶠ a in l, u a ∈ Icc 0 1)
    (hw : Tendsto w l (𝓝 (e m))) (hd : Tendsto d l (𝓝 (D s₀ m))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∃ y : ℝ, 0 ≤ y ∧ (y = 0 → w a ∈ (𝓡∂ 4).boundary W) ∧
      ‖(1 - u a) • (Θ (g (s a) (w a))).2 +
        (u a * ⟪(Θ (g 0 (w a))).2, D₀ (Θ (g 0 (w a))).1⟫_ℝ) • d a - y • D s₀ m‖ ≤ ε * y := by
  obtain ⟨c, hc, c', hc', h1⟩ := hT.eventually_exists_foot hg h hD₀ hm hmO hD h0 hs₀
  have h2 : 0 < min c c' := lt_min hc hc'
  let δ := min 1 (ε * min c c' / (2 + ‖D s₀ m‖ + c'))
  have hδ : 0 < δ := by positivity
  have hδε : δ * (2 + ‖D s₀ m‖ + c') ≤ ε * min c c' :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [(hs.prodMk hw).eventually (h1 δ hδ), hu, hd (Metric.closedBall_mem_nhds _ hδ)]
    with a ⟨y, hy, hy0, hv, hq⟩ hu hda
  set v := (Θ (g (s a) (w a))).2
  set q := ⟪(Θ (g 0 (w a))).2, D₀ (Θ (g 0 (w a))).1⟫_ℝ
  have hda' : ‖d a - D s₀ m‖ ≤ δ := mem_closedBall_iff_norm.1 hda
  have hda1 : ‖d a‖ ≤ 1 + ‖D s₀ m‖ := by
    have h3 := norm_add_le (d a - D s₀ m) (D s₀ m)
    rw [sub_add_cancel] at h3
    linarith [min_le_left 1 (ε * min c c' / (2 + ‖D s₀ m‖ + c'))]
  have h3 : min c c' ≤ (1 - u a) * c + u a * c' := by
    nlinarith [hu.1, hu.2, min_le_left c c', min_le_right c c']
  refine ⟨y * ((1 - u a) * c + u a * c'), mul_nonneg hy (h2.le.trans h3), fun h => hy0
    ((mul_eq_zero.1 h).resolve_right (h2.trans_le h3).ne'), ?_⟩
  have h4 : (1 - u a) • v + (u a * q) • d a - (y * ((1 - u a) * c + u a * c')) • D s₀ m =
      (1 - u a) • (v - (y * c) • D s₀ m) + (u a * (q - y * c')) • d a +
        (u a * (y * c')) • (d a - D s₀ m) := by module
  rw [h4]
  have h5 : ‖(1 - u a) • (v - (y * c) • D s₀ m)‖ ≤ 1 * (δ * y) := by
    rw [norm_smul]
    exact mul_le_mul (by rw [Real.norm_of_nonneg] <;> linarith [hu.1, hu.2]) hv (norm_nonneg _)
      zero_le_one
  have h6 : ‖(u a * (q - y * c')) • d a‖ ≤ 1 * (δ * y) * (1 + ‖D s₀ m‖) := by
    rw [norm_smul, norm_mul]
    gcongr
    · rw [Real.norm_of_nonneg hu.1]
      exact hu.2
    · exact hq
  have h7 : ‖(u a * (y * c')) • (d a - D s₀ m)‖ ≤ 1 * (y * c') * δ := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hu.1, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact hu.2
  calc _ ≤ 1 * (δ * y) + 1 * (δ * y) * (1 + ‖D s₀ m‖) + 1 * (y * c') * δ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h5 h6)) h7)
    _ = δ * (2 + ‖D s₀ m‖ + c') * y := by ring
    _ ≤ ε * min c c' * y := by gcongr
    _ ≤ ε * ((1 - u a) * c + u a * c') * y := by gcongr
    _ = _ := by ring

/-- A number and a point of three-space. -/
def stacked : ℝ × R3 →L[ℝ] R4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x.1, x.2 0, x.2 1, x.2 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun a x => by ext i; fin_cases i <;> simp }

/-- The number and the point can be read off. -/
theorem stacked_injective : Injective stacked := fun x y h =>
  Prod.ext (congrArg (fun r : R4 => r 0) h) (PiLp.ext fun i => by
    have h1 := congrArg (fun r : R4 => r i.succ) h
    fin_cases i <;> exact h1)

/-- **Coordinates near the edge** reverse the orientation. -/
theorem IsSheet.preservesAt_stacked (h : IsSheet j N P D o e g) (hT : IsTube j N P Θ O)
    {D₀ : R3 → R3} (hD₀ : ContDiff ℝ ∞ D₀) {m : U} (hm : m ∈ P) (hmO : j m ∈ O) (hD : D₀ m = D m)
    (h0 : D m ≠ 0) : o.PreservesAt (-Manifold.Orientation.euclidean 4)
      (fun w => stacked (⟪(Θ (g w)).2, D₀ (Θ (g w)).1⟫_ℝ, (Θ (g w)).1)) (e m) := by
  obtain ⟨hA, a, ha, hLa⟩ := h.mfderiv_tube hT hm hmO
  obtain ⟨c, hc0, hc, hco⟩ := h.exists_basis m
  let A : R3 →L[ℝ] R4 := mfderiv (𝓡 3) (𝓡∂ 4) e m
  let L : R4 →L[ℝ] R3 × R3 := mfderiv (𝓡∂ 4) 𝓘(ℝ, R3 × R3) (Θ ∘ g) (e m)
  have h1 : HasFDerivAt (fun x : R3 × R3 => stacked (⟪x.2, D₀ x.1⟫_ℝ, x.1))
      (stacked.comp (((innerSL ℝ (D₀ m)).comp (.snd ℝ R3 R3)).prod (.fst ℝ R3 R3)))
        ((Θ ∘ g) (e m)) := by
    rw [comp_apply, h.apply_edge, hT.apply_core m hmO]
    exact stacked.hasFDerivAt.comp _ ((hasFDerivAt_inner_field hD₀ m).prodMk hasFDerivAt_fst)
  have h2 := HasMFDerivAt.comp (e m) h1.hasMFDerivAt ((hT.contDiff.contMDiff.comp
    h.contMDiff).mdifferentiable (by simp) (e m)).hasMFDerivAt
  have hn : Module.finrank ℝ R4 = 4 := finrank_euclideanSpace_fin
  let F : R4 →L[ℝ] R4 := mfderiv (𝓡∂ 4) 𝓘(ℝ, R4) (fun w => stacked
    (⟪(Θ (g w)).2, D₀ (Θ (g w)).1⟫_ℝ, (Θ (g w)).1)) (e m)
  have hF : ∀ x, F x = stacked (⟪D m, (L x).2⟫_ℝ, (L x).1) := fun x => by
    rw [← hD]
    exact DFunLike.congr_fun h2.mfderiv x
  have h4 : ∀ i : Fin 3, L (c i.succ) = (EuclideanSpace.single i 1, 0) := fun i =>
    (congrArg L (hc i)).trans (hA _)
  have h5 : ∀ i : Fin 3, F (c i.succ) = EuclideanSpace.single i.succ 1 := fun i => by
    rw [hF, h4, inner_zero_right]
    ext k
    fin_cases i <;> fin_cases k <;> simp [stacked]
  have h6 : F (c 0) 0 < 0 := by
    have h7 : F (c 0) 0 = a * c 0 0 * ⟪D m, D m⟫_ℝ := by
      rw [hF, ← real_inner_smul_right, ← hLa]
      rfl
    rw [h7]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hc0) (real_inner_self_pos.2 h0)
  have h7 : ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det fun i => F (c i)) = F (c 0) 0 := by
    rw [Module.Basis.det_apply, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h8 : ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix fun i => F (c i)).submatrix
        Fin.succ Fin.succ = 1 := by
      ext i k
      simp [Module.Basis.toMatrix_apply, h5, Matrix.one_apply]
    simp [h8, Module.Basis.toMatrix_apply, h5]
  exact Manifold.Orientation.preservesAt_neg_of_basis_det_neg hn hn c
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis hco (Module.Basis.orientation_reindex _ _).symm
      (h7.trans_lt h6)

end BareCurves
