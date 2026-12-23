/-
Maps defined on collars and pushed along time, for embeddings of bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.CollarChart
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedCylinder
import Canon.Bordism.HalfLine
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Bordism.CylinderCollar

/-!
# Prescribed germs on collars

Tools for embedding collared manifolds: a map is smooth and an immersion where it is so after
composition with a collar; the collar chart `(t, x) ↦ (t / (1 + 2 t), e x)` and its orientation;
and a reparametrisation of time which moves all early times past `3 / 4`.

## Main results

* `Bridge.Bord2.contMDiffAt_of_comp`, `contMDiffAt_and_injective_of_comp`, `preservesAt_of_comp`.
* `Bridge.Bord2.exists_push`, `exists_pos_forall_lt_mem`.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

/-- The sublevel sets of a function on a compact space lie in every neighbourhood of the set
where it is not positive, from some level on. -/
theorem exists_pos_forall_lt_mem {X : Type*} [TopologicalSpace X] [CompactSpace X] {f : X → ℝ}
    (hf : Continuous f) {O : Set X} (hO : IsOpen O) (h : ∀ x, f x ≤ 0 → x ∈ O) :
    ∃ δ > 0, ∀ x, f x < δ → x ∈ O := by
  rcases Oᶜ.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x _ => not_not.1 fun hx => (he.le hx).elim⟩
  · obtain ⟨z, hz, hmin⟩ := hO.isClosed_compl.isCompact.exists_isMinOn hne hf.continuousOn
    refine ⟨f z, lt_of_not_ge fun h' => hz (h z h'), fun x hx => not_not.1 fun hxO => ?_⟩
    exact absurd (hmin hxO) (not_le.2 hx)

/-- There is an increasing reparametrisation of the line which is the identity below `δ / 2` and
above `19 / 20` and moves the times from `δ` on past `3 / 4`. -/
theorem exists_push {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t ≤ δ / 2, h t = t) ∧
      (∀ t, 19 / 20 ≤ t → h t = t) ∧ ∀ t, δ ≤ t → 3 / 4 ≤ h t := by
  set g : ℝ → ℝ := fun t => 4 / 5 + (t - δ) / 20 with hg
  have hgc : ContDiff ℝ ∞ g := by fun_prop
  have hgd : ∀ t, 0 < deriv g t := fun t => by
    rw [show g = fun t => 4 / 5 + (t - δ) / 20 from rfl]
    simp
  have hid : ∀ t : ℝ, 0 < deriv (id : ℝ → ℝ) t := fun t => by simp
  obtain ⟨f, hf, hfd, hfl, hfr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show (9 : ℝ) / 10 < 19 / 20 by norm_num) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) hgc.contDiffOn contDiff_id.contDiffOn (fun t _ => hgd t) (fun t _ => hid t)
    fun t ht => by simp only [g, id]; linarith [ht.1, ht.2]
  obtain ⟨h, hh, hhd, hhl, hhr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show δ / 2 < δ by linarith) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    contDiff_id.contDiffOn hf.contDiffOn (fun t _ => hid t) (fun t _ => hfd t) fun t ht => by
      rw [hfl t (by linarith [ht.2]), id]
      simp only [g]
      linarith [ht.1, ht.2]
  refine ⟨h, hh, hhd, fun t ht => hhl t ht, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hhr t (by linarith), hfr t ht, id]
  · refine le_trans ?_ ((strictMono_of_deriv_pos hhd).monotone ht)
    rw [hhr δ le_rfl, hfl δ (by linarith)]
    simp only [g]
    norm_num

section Comp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {A : Type*} [TopologicalSpace A] [ChartedSpace H' A]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A map which near the image of a point under a local diffeomorphism is read as a smooth map is
smooth there. -/
theorem contMDiffAt_of_comp {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {X₁ : Type*} [TopologicalSpace X₁]
    [ChartedSpace H₁ X₁] {f : A → M} {p : A} (hf : IsLocalDiffeomorphAt I' I ∞ f p) {G : M → X₁}
    {g : A → X₁} (hg : ContMDiffAt I' I₁ ∞ g p) (hGg : G ∘ f =ᶠ[𝓝 p] g) :
    ContMDiffAt I I₁ ∞ G (f p) := by
  obtain ⟨Φ, hp, hΦ⟩ := hf
  have hfp : f p = Φ p := hΦ hp
  have hlinv : Φ.symm (f p) = p := by rw [hfp]; exact Φ.left_inv hp
  have hs : ContMDiffAt I I' ∞ Φ.symm (f p) :=
    (Φ.symm.contMDiffOn).contMDiffAt (Φ.symm.open_source.mem_nhds (hfp ▸ Φ.map_source hp))
  refine ((hlinv.symm ▸ hg : ContMDiffAt I' I₁ ∞ g (Φ.symm (f p))).comp (f p)
    hs).congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ z in 𝓝 (f p), z ∈ Φ.target :=
    Φ.open_target.mem_nhds (hfp ▸ Φ.map_source hp)
  have h2 : ∀ᶠ z in 𝓝 (f p), G (f (Φ.symm z)) = g (Φ.symm z) :=
    hs.continuousAt.tendsto.eventually (by rw [hlinv]; exact hGg)
  filter_upwards [h1, h2] with z hz hz'
  rw [comp_apply, ← hz', hΦ (Φ.symm.map_source hz)]
  exact congrArg G (Φ.right_inv hz).symm

/-- A map which near the image of a point under a local diffeomorphism is read as a smooth
immersion is smooth there, with injective differential. -/
theorem contMDiffAt_and_injective_of_comp {f : A → M} {p : A}
    (hf : IsLocalDiffeomorphAt I' I ∞ f p) {G : M → W} {g : A → W}
    (hg : ContMDiffAt I' 𝓘(ℝ, W) ∞ g p) (hGg : G ∘ f =ᶠ[𝓝 p] g) :
    ContMDiffAt I 𝓘(ℝ, W) ∞ G (f p) ∧
      (Injective (mfderiv I' 𝓘(ℝ, W) g p) → Injective (mfderiv I 𝓘(ℝ, W) G (f p))) := by
  have hG := contMDiffAt_of_comp hf hg hGg
  obtain ⟨Φ, hp, hΦ⟩ := hf
  refine ⟨hG, fun hinj => ?_⟩
  have hfd : MDifferentiableAt I' I f p :=
    (IsLocalDiffeomorphAt.mdifferentiableAt ⟨Φ, hp, hΦ⟩ (by simp))
  have hd := mfderiv_comp p (hG.mdifferentiableAt (by simp)) hfd
  rw [hGg.mfderiv_eq] at hd
  have hb : Bijective (mfderiv I' I f p) :=
    ((IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv ⟨Φ, hp, hΦ⟩ (by simp))).bijective
  intro u v huv
  obtain ⟨u', rfl⟩ := hb.2 u
  obtain ⟨v', rfl⟩ := hb.2 v
  rw [hinj ((DFunLike.congr_fun hd u').trans (huv.trans (DFunLike.congr_fun hd v').symm))]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I 1 M] [IsManifold I' 1 A]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X : Type*}
  [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold I'' 1 X]

/-- A map preserves orientations at the image of a point if it does so after an
orientation-preserving map. -/
theorem preservesAt_of_comp {oA : Manifold.Orientation I' A} {o : Manifold.Orientation I M}
    {o'' : Manifold.Orientation I'' X} {f : A → M} {p : A} {g : M → X} {ψ : A → X}
    (hfd : MDifferentiableAt I' I f p) (hgd : MDifferentiableAt I I'' g (f p))
    (hψ : g ∘ f =ᶠ[𝓝 p] ψ) (hf : oA.PreservesAt o f p) (h : oA.PreservesAt o'' ψ p) :
    o.PreservesAt o'' g (f p) := by
  rw [Manifold.Orientation.preservesAt_iff_other] at hf h ⊢
  have hd := mfderiv_comp p hgd hfd
  rw [hψ.mfderiv_eq] at hd
  refine Canon.PreservesOrientation.of_comp_right
    (A := (Canon.differential I' I f p).toLinearMap) hf ?_
  have he : (Canon.differential I I'' g (f p)).toLinearMap.comp
      (Canon.differential I' I f p).toLinearMap = (Canon.differential I' I'' ψ p).toLinearMap :=
    LinearMap.ext fun v => (DFunLike.congr_fun hd v).symm
  have hfg : o''.toFun (g (f p)) = o''.toFun (ψ p) := by
    have := hψ.self_of_nhds
    simp only [comp_apply] at this
    rw [this]
  rw [he, hfg]
  exact h

end Comp

/-- The unit vector of the half line is positive for its standard orientation. -/
theorem isPositiveFrame_halfLine (t : EuclideanHalfSpace 1) :
    Canon.IsPositiveFrame (BordismB.halfLine.toFun t) fun _ =>
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  have hb : (fun _ => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) = ⇑b := by
    funext i
    simp [b, Subsingleton.elim _ (0 : Fin 1)]
  rw [hb]
  exact Canon.isPositiveFrame_orientation_self b

/-- The opposite vector is positive for the opposite orientation. -/
theorem isPositiveFrame_neg_halfLine (t : EuclideanHalfSpace 1) :
    Canon.IsPositiveFrame ((-BordismB.halfLine).toFun t) fun _ =>
      (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  show Canon.IsPositiveFrame (-b.orientation) _
  rw [Basis.orientation, Canon.isPositiveFrame_neg_rayOfNeZero]
  have hb : (fun _ => (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) =
      fun i => (-1 : ℝ) • b i := by
    funext i
    simp [b, Subsingleton.elim _ (0 : Fin 1)]
  rw [hb, AlternatingMap.map_smul_univ, Basis.det_self]
  simp

/-- The time coordinate `f ∘ profile` of a collar, for a smooth function `f`. -/
theorem hasMFDerivAt_time {f : ℝ → ℝ} {f' : ℝ} (t : EuclideanHalfSpace 1)
    (hf : HasDerivAt f f' (BordismB.collarProfile (t.1 0))) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun z : EuclideanHalfSpace 1 => f (BordismB.collarProfile (z.1 0))) t
      ((f' * (1 / (1 + 2 * t.1 0) ^ 2)) •
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := by
  have h := (hf.comp _ (hasDerivAt_collarProfile (r := t.1 0)
    (by linarith [Manifold.halfLineCoord_nonneg t, show Manifold.halfLineCoord t = t.1 0 from
        rfl]))).hasFDerivAt
  refine (h.hasMFDerivAt.comp t (Manifold.hasMFDerivAt_halfLineCoord t)).congr_mfderiv ?_
  ext v
  exact mul_comm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (id (α := EuclideanSpace ℝ (Fin 1)) v))
    (f' * (1 / (1 + 2 * t.1 0) ^ 2))

/-- The profile of a collar is smooth. -/
theorem contMDiff_profile :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun z : EuclideanHalfSpace 1 => BordismB.collarProfile (z.1 0) :=
  fun z => ((BordismB.contDiffOn_collarProfile.contDiffAt (isOpen_Ioi.mem_nhds
    (show -(1 / 2) < z.1 0 by linarith [Manifold.halfLineCoord_nonneg z,
      show Manifold.halfLineCoord z = z.1 0 from rfl]))).contMDiffAt).comp z
        Manifold.contMDiff_halfLineCoord.contMDiffAt

end Bridge.Bord2
