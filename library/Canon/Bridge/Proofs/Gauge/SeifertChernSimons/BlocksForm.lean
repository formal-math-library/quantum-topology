import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.BlockCharts
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Gluing
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Regularity

/-!
# The flat connection on Seifert blocks

A flat model on the pants times the circle which is abelian at the three ends and whose meridian
weights are integers glues with three torus models to a flat connection on Seifert blocks.

## Main results

* `Gauge.EndModel`: the properties of a model on the pants; `Gauge.exists_endModel`: there is one.
* `Gauge.exists_flat_on_blocks`: the connection.
-/

noncomputable section

open Set Filter Function Module Matrix Manifold3 Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology

namespace Gauge

/-- The neighbourhoods of the three ends on which a pants model is abelian. -/
def pantsEnd : Fin 3 → Set ℂ := ![{z | 6 < ‖z‖}, {z | ‖z + 2‖ < 1}, {z | ‖z - 2‖ < 1}]

theorem endRegion_subset_pantsEnd (i : Fin 3) : endRegion i ⊆ pantsEnd i := by
  intro z hz
  fin_cases i <;> simp [endRegion, pantsEnd] at hz ⊢
  · have := norm_add_le z (2 : ℂ)
    norm_num at this
    linarith
  · linarith
  · linarith

/-- A flat periodic model on the pants times the line, abelian at the ends: at the `i`-th one
`η i` times the angle, in the sense of the boundary circle, plus `π k dφ`, along the axis `v i`. -/
structure EndModel (k : ℤ) (η : Fin 3 → ℝ) (v : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (c : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  isLinearMap : ∀ t, IsLinearMap ℝ (c t)
  contDiffOn : ∀ w i j,
    ContDiffOn ℝ ∞ (fun t => c t w i j) {t | planeProj t ≠ -2 ∧ planeProj t ≠ 2}
  flat : ∀ t, planeProj t ≠ -2 ∧ planeProj t ≠ 2 → ∀ u w, Canon.curvature c t u w = 0
  mem_su : ∀ t w, (c t w)ᴴ = -c t w ∧ (c t w).trace = 0
  periodic : ∀ (n : ℤ) t w, c (t + Pi.single 2 (n : ℝ)) w = c t w
  mem : ∀ i, v i ∈ specialUnitaryGroup (Fin 2) ℂ
  ends : ∀ i t, planeProj t ∈ pantsEnd i → ∀ w, c t w =
    (η i * endSign i * (planeProj w / (planeProj t - endCentre i)).im + Real.pi * k * w 2) •
      conjAxis (v i)

/-- For three rotations that compose there is a model with their axes and the weights
`(α₃, -α₁, -α₂)`, of known integral over the slab. -/
theorem exists_endModel {u₁ u₂ u₃ : Matrix (Fin 2) (Fin 2) ℂ} {α₁ α₂ α₃ : ℝ} (k : ℤ)
    (h₁ : u₁ ∈ specialUnitaryGroup (Fin 2) ℂ) (h₂ : u₂ ∈ specialUnitaryGroup (Fin 2) ℂ)
    (h₃ : u₃ ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hrel : conjRotation u₃ (2 * Real.pi * α₃) = conjRotation u₂ (Real.pi * α₂) *
      conjRotation u₁ (2 * Real.pi * α₁) * conjRotation u₂ (Real.pi * α₂)) :
    ∃ (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (v : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ),
      EndModel k ![α₃, -α₁, -α₂] v
          (pantsModel k γ pantsParameter (planarConnection u₁ u₂ α₁ α₂ G)) ∧
        g ∈ specialUnitaryGroup (Fin 2) ℂ ∧ (∀ z, ‖z‖ ≤ 5 → G z = g) ∧
        (∀ z, 26 ≤ ‖z‖ ^ 2 → G z = outerGauge u₁ u₂ u₃ α₁ α₂ α₃ z) ∧
        ∫ t in pantsSlab, Canon.chernSimonsDensity
            (pantsModel k γ pantsParameter (planarConnection u₁ u₂ α₁ α₂ G)) t =
          -(4 * Real.pi ^ 2 * k * (α₃ - α₁ - α₂)) := by
  obtain ⟨G, g, γ, hG, hS, hg, hin, hout, hγ, hγS, e₁, e₂, e₃, hI⟩ :=
    exists_pantsModel_ends k h₁ h₂ h₃ hrel
  have hg' : gᴴ ∈ specialUnitaryGroup (Fin 2) ℂ :=
    (star (⟨g, hg⟩ : specialUnitaryGroup (Fin 2) ℂ)).2
  have hu : ∀ s, (γ s)ᴴ * γ s = 1 := fun s =>
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hγS s)).1
  have hGu : ∀ y, (G y)ᴴ * G y = 1 := fun y =>
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hS y)).1
  set Ω : Set ℂ := {z | z ≠ -2 ∧ z ≠ 2}
  have hΩ : IsOpen Ω := isOpen_ne.inter isOpen_ne
  have ha : ∀ v i j, ContDiffOn ℝ ∞
      (fun z => planarConnection u₁ u₂ α₁ α₂ G z v i j) Ω := fun v i j z hz =>
    (contDiffAt_planarConnection hG hz v i j).contDiffWithinAt
  refine ⟨G, γ, ![u₃, gᴴ * u₁, gᴴ * u₂], g, ⟨fun t => ?_, fun w i j => ?_, fun t ht u w => ?_,
    fun t w => ?_, ?_, ?_, ?_⟩, hg, hin, hout, hI⟩
  · exact isLinearMap_gaugeTransformed (isLinearMap_planarLift G t)
  · exact contDiffOn_gaugeTransformed (contDiff_axisTwist hγ contDiff_pantsParameter)
      (fun v => contDiffOn_planarLift ha v) w i j
  · exact curvature_pantsModel hΩ hγ contDiff_pantsParameter hu ha ht
      (curvature_planarConnection hG hGu ht) u w
  · exact gaugeTransformed_mem_su (contDiff_axisTwist hγ contDiff_pantsParameter)
      (axisTwist_mem hγS _) (planarConnection_mem_su (mem_specialUnitaryGroup_iff.1 h₁).1
        (mem_specialUnitaryGroup_iff.1 h₂).1 hG hS _ _)
  · intro n t w
    induction n using Int.induction_on generalizing t with
    | zero => simp
    | succ m ih =>
      rw [Int.cast_add, Int.cast_one, Pi.single_add, ← add_assoc,
        pantsModel_add_single hγ contDiff_pantsParameter, ih]
    | pred m ih =>
      have h := pantsModel_add_single (a := planarConnection u₁ u₂ α₁ α₂ G) (k := k) hγ
        contDiff_pantsParameter (t + Pi.single 2 ((-m - 1 : ℤ) : ℝ)) w
      rw [← h, add_assoc, ← Pi.single_add, ← ih t]
      congr 2
      push_cast
      ring_nf
  · intro i
    fin_cases i
    exacts [h₃, mul_mem hg' h₁, mul_mem hg' h₂]
  · intro i t ht w
    fin_cases i <;> simp [pantsEnd] at ht
    · rw [e₃ t ht w]
      simp [endSign, endCentre]
    · rw [e₁ t ht w]
      simp [endSign, endCentre]
    · rw [e₂ t ht w]
      simp [endSign, endCentre]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {o : Canon.ManifoldOrientation (𝓡 3) N}
  {α β a b : Fin 3 → ℤ} (B : SeifertBlocks (Manifold.Orientation.ofOther o) α β a b)
  {k : ℤ} {η : Fin 3 → ℝ} {v : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
  {c : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ}

/-- The longitude weight of the `i`-th torus. -/
def longitudeWeight (k : ℤ) (η : Fin 3 → ℝ) (a b : Fin 3 → ℤ) (i : Fin 3) : ℝ :=
  η i * b i + k / 2 * a i

omit [T2Space N] in
theorem mem_halfTori_of_le (i : Fin 3) {p : Fin 3 → ℝ} (h0 : 0 < p 0) (h : p 0 ≤ 1 / 2) :
    shellChart B i p ∈ halfTori B :=
  mem_iUnion.2 ⟨i, _, by simpa [norm_planeProj_polarChart, abs_of_pos h0] using h, rfl⟩

omit [T2Space N] in
/-- A pants point which is a shell point lies at an end, far out in the torus. -/
theorem pants_shell_meet {i : Fin 3} {t p : Fin 3 → ℝ} (ht : t ∈ pantsDomain B)
    (hp : p ∈ shellDomain) (h : pantsChart B t = shellChart B i p) :
    1 / 2 < p 0 ∧ planeProj t ∈ endRegion i ∧
      ∃ n : ℤ, t = shellTransition α β a b i p + Pi.single 2 (n : ℝ) := by
  refine ⟨lt_of_not_ge fun hle => ht.2 (h ▸ mem_halfTori_of_le B i hp.1 hle), ?_⟩
  obtain ⟨n, hn⟩ := (pantsChart_eq_iff B ht.1 (shellTransition_mem_domain i p)).1
    (h.trans (shellChart_eq B i hp.1))
  refine ⟨?_, n, hn⟩
  rw [hn, map_add, show planeProj (Pi.single 2 (n : ℝ)) = 0 by simp [planeProj], add_zero]
  exact shellTransition_mem_end i hp.1 hp.2

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
theorem eq_of_mfderiv_eq_translate {g h : (Fin 3 → ℝ) → N} (e : Fin 3 → ℝ) {t : Fin 3 → ℝ}
    (he : g =ᶠ[𝓝 t] h ∘ fun q => q + e)
    (hh : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) h (t + e))
    (hinj : Injective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) h (t + e))) {v w : Fin 3 → ℝ}
    (hvw : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g t v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) h (t + e) w) : w = v :=
  (eq_fderiv_of_mfderiv_eq (T := fun q => q + e) he (differentiableAt_id.add_const _) hh hinj
    hvw).trans (by simp)

theorem pants_pants_compat (h : EndModel k η v c) {t s : Fin 3 → ℝ} (ht : t ∈ pantsDomain B)
    (hs : s ∈ pantsDomain B) (hts : pantsChart B t = pantsChart B s) {x w : Fin 3 → ℝ}
    (hxw : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (pantsChart B) t x : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (pantsChart B) s w) : c t x = c s w := by
  obtain ⟨n, hn⟩ := (pantsChart_eq_iff B hs.1 ht.1).1 hts.symm
  subst hn
  have he : pantsChart B =ᶠ[𝓝 t] pantsChart B ∘ fun q => q + Pi.single 2 (n : ℝ) := by
    filter_upwards [(isOpen_pantsDomain B).mem_nhds ht, (continuous_id.add continuous_const
      ).continuousAt.preimage_mem_nhds ((isOpen_pantsDomain B).mem_nhds hs)] with q hq hq'
    exact ((pantsChart_eq_iff B hq'.1 hq.1).2 ⟨n, rfl⟩).symm
  rw [eq_of_mfderiv_eq_translate _ he ((contMDiffAt_pantsChart B hs.1).mdifferentiableAt (by simp))
    (positive_pantsChart B hs.1).2.1 hxw, h.periodic]

omit [T2Space N] in
theorem shell_shell_compat (m : Fin 3 → ℤ) (l : Fin 3 → ℝ) (v : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    {i j : Fin 3} {p q : Fin 3 → ℝ} (hp : p ∈ shellDomain) (hq : q ∈ shellDomain)
    (hpq : shellChart B i p = shellChart B j q) {x w : Fin 3 → ℝ}
    (hxw : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (shellChart B i) p x : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (shellChart B j) q w) :
    torusModel (m i) (l i) (v i) p x = torusModel (m j) (l j) (v j) q w := by
  obtain ⟨rfl, n₁, n₂, hn⟩ := (shellChart_eq_iff B hq.1 hp.1).1 hpq.symm
  rw [add_assoc] at hn
  subst hn
  have he : shellChart B j =ᶠ[𝓝 p]
      shellChart B j ∘ fun y => y + (Pi.single 1 (n₁ : ℝ) + Pi.single 2 (n₂ : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hp.1] with y hy
    refine ((shellChart_eq_iff B ?_ hy).2 ⟨rfl, n₁, n₂, (add_assoc _ _ _).symm⟩).symm
    simpa using hy
  rw [eq_of_mfderiv_eq_translate _ he ((contMDiff_shellChart B j).mdifferentiableAt (by simp))
    (positive_shellChart B j (by simpa using hp.1)).2.1 hxw, ← add_assoc,
    torusModel_add _ _ _ 2 (by decide), torusModel_add _ _ _ 1 (by decide)]

omit [T2Space N] in
theorem core_core_compat (l : Fin 3 → ℝ) (v : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin 3}
    {t s : Fin 3 → ℝ} (hts : coreChart B i t = coreChart B j s) {x w : Fin 3 → ℝ}
    (hxw : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (coreChart B i) t x : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (coreChart B j) s w) :
    (-(2 * Real.pi * l i * x 2)) • conjAxis (v i) =
      (-(2 * Real.pi * l j * w 2)) • conjAxis (v j) := by
  obtain ⟨rfl, n, hn⟩ := (coreChart_eq_iff B).1 hts.symm
  subst hn
  rw [eq_of_mfderiv_eq_translate (g := coreChart B j) (h := coreChart B j)
    (Pi.single 2 (n : ℝ)) (.of_forall fun q => (coreChart_add B j q n).symm)
    ((contMDiff_coreChart B j).mdifferentiableAt (by simp)) (positive_coreChart B j _).2.1 hxw]

omit [T2Space N] in
theorem shell_pants_compat (h : EndModel k η v c) (m : Fin 3 → ℤ)
    (hm : ∀ i, η i * β i + k / 2 * α i = m i) {i : Fin 3} {p t : Fin 3 → ℝ}
    (hp : p ∈ shellDomain) (ht : t ∈ pantsDomain B)
    (hpt : shellChart B i p = pantsChart B t) {x w : Fin 3 → ℝ}
    (hxw : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (shellChart B i) p x : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (pantsChart B) t w) :
    torusModel (m i) (longitudeWeight k η a b i) (v i) p x = c t w := by
  obtain ⟨hr, hend, n, hn⟩ := pants_shell_meet B ht hp hpt.symm
  subst hn
  set T := shellTransition α β a b i
  have hTd := (contDiffAt_shellTransition (α := α) (β := β) (a := a) (b := b) i
    hp.1).differentiableAt (by simp)
  have he : shellChart B i =ᶠ[𝓝 p] pantsChart B ∘ fun q => T q + Pi.single 2 (n : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hp.1] with q hq
    rw [shellChart_eq B i hq]
    refine ((pantsChart_eq_iff B ?_ (shellTransition_mem_domain i q)).2 ⟨n, rfl⟩).symm
    simpa [blockChart, planeProj] using shellTransition_mem_domain (α := α) (β := β) (a := a)
      (b := b) i q
  have hw := eq_fderiv_of_mfderiv_eq (T := fun q => T q + Pi.single 2 (n : ℝ)) he
    (hTd.add_const _) ((contMDiffAt_pantsChart B ht.1).mdifferentiableAt (by simp))
    (positive_pantsChart B ht.1).2.1 hxw
  rw [fderiv_add_const] at hw
  obtain ⟨e1, e2⟩ := angle_fderiv_shellTransition (α := α) (β := β) (a := a) (b := b) i hp.1 x
  rw [h.ends i _ (endRegion_subset_pantsEnd i hend), torusModel_outer _ _ _ hr,
    show planeProj (T p + Pi.single 2 (n : ℝ)) = planeProj (T p) by simp [planeProj],
    hw, e1, e2, ← conjAxis]
  have hs : endSign i * endSign i = 1 := by fin_cases i <;> simp [endSign]
  congr 1
  simp only [longitudeWeight, ← hm i]
  linear_combination (-(2 * Real.pi * η i * ((β i : ℝ) * x 1 + (b i : ℝ) * x 2))) * hs

omit [T2Space N] in
theorem shell_core_compat (m : Fin 3 → ℤ) (l : Fin 3 → ℝ) (v : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    {i j : Fin 3} {p t : Fin 3 → ℝ} (hp : p ∈ shellDomain) (ht : t ∈ coreDomain)
    (hpt : shellChart B i p = coreChart B j t) {x w : Fin 3 → ℝ}
    (hxw : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (shellChart B i) p x : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (coreChart B j) t w) :
    torusModel (m i) (l i) (v i) p x = (-(2 * Real.pi * l j * w 2)) • conjAxis (v j) := by
  obtain ⟨rfl, n, hn⟩ := (coreChart_eq_iff B).1 hpt.symm
  subst hn
  have hp0 : p 0 < 1 / 4 := by
    simpa [coreDomain, planeProj_single_two, map_add, norm_planeProj_polarChart,
      abs_of_pos hp.1, show planeProj (Pi.single 2 (n : ℝ)) = 0 by simp [planeProj]] using ht
  have hd := contDiff_polarChart.differentiable (by simp) p
  have he : shellChart B j =ᶠ[𝓝 p] coreChart B j ∘ fun q => polarChart q + Pi.single 2 (n : ℝ) :=
    .of_forall fun q => (coreChart_add B j (polarChart q) n).symm
  have hw := eq_fderiv_of_mfderiv_eq (T := fun q => polarChart q + Pi.single 2 (n : ℝ)) he
    (hd.add_const _) ((contMDiff_coreChart B j).mdifferentiableAt (by simp))
    (positive_coreChart B j _).2.1 hxw
  rw [fderiv_add_const] at hw
  have h2 : fderiv ℝ polarChart p x 2 = x 2 := by
    have h' := (hasFDerivAt_pi'.1 hd.hasFDerivAt 2).unique
      ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 p).congr_of_eventuallyEq
        (.of_forall polarChart_two))
    simpa using congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L x) h'
  rw [torusModel_inner _ _ _ hp0, hw, h2, conjAxis]

/-- **The flat connection on the blocks.** -/
theorem exists_flat_on_blocks (h : EndModel k η v c) (m : Fin 3 → ℤ)
    (hm : ∀ i, η i * β i + k / 2 * α i = m i) :
    ∃ A : Canon.MatrixOneForm (𝓡 3) N 2, Canon.IsSUConnection A ∧ Canon.IsFlatConnection A ∧
      (∀ t ∈ pantsDomain B, ∀ w, A.pullback (pantsChart B) t w = c t w) ∧
      (∀ i, ∀ p ∈ shellDomain, ∀ w, A.pullback (shellChart B i) p w =
        torusModel (m i) (longitudeWeight k η a b i) (v i) p w) ∧
      ∀ i, ∀ t ∈ coreDomain, ∀ w, A.pullback (coreChart B i) t w =
        (-(2 * Real.pi * longitudeWeight k η a b i * w 2)) • conjAxis (v i) := by
  set l := longitudeWeight k η a b
  let U : Unit ⊕ Fin 3 ⊕ Fin 3 → Set (Fin 3 → ℝ) :=
    Sum.elim (fun _ => pantsDomain B) (Sum.elim (fun _ => shellDomain) fun _ => coreDomain)
  let g : Unit ⊕ Fin 3 ⊕ Fin 3 → (Fin 3 → ℝ) → N :=
    Sum.elim (fun _ => pantsChart B) (Sum.elim (shellChart B) (coreChart B))
  let f : Unit ⊕ Fin 3 ⊕ Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
    Sum.elim (fun _ => c) (Sum.elim (fun i => torusModel (m i) (l i) (v i))
      fun i _ w => (-(2 * Real.pi * l i * w 2)) • conjAxis (v i))
  have hvu : ∀ i, v i ∈ unitaryGroup (Fin 2) ℂ := fun i =>
    (mem_specialUnitaryGroup_iff.1 (h.mem i)).1
  have hPC : ∀ t ∈ pantsDomain B, ∀ i, ∀ s ∈ coreDomain, pantsChart B t ≠ coreChart B i s :=
    fun t ht i s hs he => ht.2 (he ▸ mem_iUnion.2 ⟨i, s, by
      have : ‖planeProj s‖ < 1 / 4 := hs
      show ‖planeProj s‖ ≤ 1 / 2
      linarith, rfl⟩)
  obtain ⟨A, hA, hflat, hkey⟩ := exists_flat_of_parametrisations (I := 𝓡 3) (M := N)
    (U := U) (g := g) (b := f)
    (by
      rintro (_ | i | i)
      exacts [isOpen_pantsDomain B, isOpen_shellDomain, isOpen_coreDomain])
    (by
      rintro (_ | i | i)
      exacts [fun t ht => (contMDiffAt_pantsChart B ht.1).contMDiffWithinAt,
        (contMDiff_shellChart B i).contMDiffOn, (contMDiff_coreChart B i).contMDiffOn])
    (by
      rintro (_ | i | i) t ht
      exacts [(positive_pantsChart B ht.1).2, (positive_shellChart B i ht.1).2,
        (positive_coreChart B i t).2])
    (fun x => by
      rcases exists_mem_charts B x with ⟨t, ht, e⟩ | ⟨i, t, ht, e⟩ | ⟨i, t, ht, e⟩
      exacts [⟨Sum.inl (), t, ht, e⟩, ⟨Sum.inr (Sum.inl i), t, ht, e⟩,
        ⟨Sum.inr (Sum.inr i), t, ht, e⟩])
    (by
      rintro (_ | i | i) t
      exacts [h.isLinearMap t, isLinearMap_gaugeTransformed (isLinearMap_longitudeForm _ _),
        ⟨fun x y => by simp only [f, Sum.elim_inr, Pi.add_apply, mul_add, neg_add, add_smul],
          fun r x => by
            simp only [f, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, smul_smul]
            ring_nf⟩])
    (by
      rintro (_ | i | i) w p q <;> simp only [f, U, Sum.elim_inl, Sum.elim_inr]
      · exact (h.contDiffOn w p q).mono fun t ht => planeProj_ne_of_mem_domain ht.1
      · have hl : ∀ x p' q', ContDiffOn ℝ ∞ (fun t => longitudeForm (l i) t x p' q')
            shellDomain := fun x p' q' => by
          simp only [longitudeForm]
          exact contDiffOn_const
        exact contDiffOn_gaugeTransformed (contDiff_torusWinding (m i) (v i)) hl w p q
      · exact contDiffOn_const)
    (by
      rintro (_ | i | i) t ht x w
      exacts [h.flat t (planeProj_ne_of_mem_domain ht.1) x w,
        curvature_torusModel _ _ (mem_unitaryGroup_iff.1 (hvu i)) t x w, by
        show Canon.curvature
          (fun _ y => (-(2 * Real.pi * l i * y 2)) • conjAxis (v i)) t x w = 0
        have hd : ∀ y z, Canon.directionalDerivative
            (fun _ y => (-(2 * Real.pi * l i * y 2)) • conjAxis (v i)) t y z = 0 := fun y z => by
          ext p q
          simp [Canon.directionalDerivative]
        simp only [Canon.curvature, hd, smul_mul_assoc, mul_smul_comm, smul_smul,
          mul_comm (-(2 * Real.pi * l i * x 2)), sub_self, add_zero]])
    (by
      rintro (_ | i | i) t _ w
      exacts [h.mem_su t w, gaugeTransformed_mem_su (contDiff_torusWinding _ _)
        (torusWinding_mem _ (h.mem i)) (longitudeForm_mem_su _ _ _), ⟨by
          simp [f, conjTranspose_conjAxis], by simp [f, trace_conjAxis (hvu i)]⟩])
    (by
      rintro (_ | i | i) (_ | j | j) t ht s hs e x w hxw
      exacts [pants_pants_compat B h ht hs e hxw,
        (shell_pants_compat B h m hm hs ht e.symm hxw.symm).symm, absurd e (hPC t ht j s hs),
        shell_pants_compat B h m hm ht hs e hxw, shell_shell_compat B m l v ht hs e hxw,
        shell_core_compat B m l v ht hs e hxw, absurd e.symm (hPC s hs i t ht),
        (shell_core_compat B m l v hs ht e.symm hxw.symm).symm,
        core_core_compat B l v e hxw])
  exact ⟨A, hA, hflat, hkey (Sum.inl ()), fun i => hkey (Sum.inr (Sum.inl i)),
    fun i => hkey (Sum.inr (Sum.inr i))⟩

end Gauge

end
