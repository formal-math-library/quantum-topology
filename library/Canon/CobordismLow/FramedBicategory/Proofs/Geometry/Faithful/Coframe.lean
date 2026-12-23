import Canon.Lemmas.CobordismLow.Winding
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Coframings of surfaces and their turnings

A framing of a surface is the same thing as a coframing, a function on the tangent bundle with
complex values that is a linear isomorphism on every fibre. Along a path of nonzero tangent
vectors a coframing turns a number of times, and the change of this number from one coframing to
another is kept by homotopies of coframings that are fixed over the ends of the path.

## Main definitions

* `CobordismLow.IsCoframing Θ`
* `CobordismLow.turning Θ σ a b`: the turns of `Θ` along the path of vectors `σ`.
* `CobordismLow.CoframesHomotopic Θ Θ'`: homotopy fixed outside a compact set.
* `CobordismLow.relTurning Θ Θ₀ σ`: the change of turning along a proper path.

## Main results

* `CobordismLow.CoframesHomotopic.turning_eq`, `CobordismLow.CoframesHomotopic.relTurning_eq`
* `CobordismLow.coframesHomotopic_comp_tangentMap`: pulling back along the end of a compactly
  supported family of diffeomorphisms gives a homotopic coframing.
-/

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace CobordismLow

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A coframing: a continuous function on the tangent bundle with complex values that is linear and
injective on each fibre. -/
structure IsCoframing (Θ : TangentBundle (𝓡 2) F → ℂ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous Θ
  /-- It is additive on each fibre. -/
  map_add : ∀ (p : F) (v w : TangentSpace (𝓡 2) p), Θ ⟨p, v + w⟩ = Θ ⟨p, v⟩ + Θ ⟨p, w⟩
  /-- It is homogeneous on each fibre. -/
  map_smul : ∀ (p : F) (c : ℝ) (v : TangentSpace (𝓡 2) p), Θ ⟨p, c • v⟩ = c • Θ ⟨p, v⟩
  /-- It vanishes at no nonzero vector. -/
  eq_zero : ∀ (p : F) (v : TangentSpace (𝓡 2) p), Θ ⟨p, v⟩ = 0 → v = 0

variable {F' : Type*} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  [IsManifold (𝓡 2) ∞ F']

variable {Θ Θ' Θ'' Θ₀ : TangentBundle (𝓡 2) F → ℂ}

/-- A coframing is nonzero at every nonzero vector. -/
theorem IsCoframing.ne_zero (h : IsCoframing Θ) {w : TangentBundle (𝓡 2) F} (hw : w.2 ≠ 0) :
    Θ w ≠ 0 := fun h' ↦ hw (h.eq_zero w.1 w.2 h')

/-- The pull-back of a coframing along a smooth map with injective differentials is a coframing. -/
theorem IsCoframing.comp_tangentMap {f : F' → F} (h : IsCoframing Θ)
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f)
    (hinj : ∀ p, Injective (mfderiv (𝓡 2) (𝓡 2) f p)) :
    IsCoframing (Θ ∘ tangentMap (𝓡 2) (𝓡 2) f) where
  continuous := h.continuous.comp (hf.continuous_tangentMap (by simp))
  map_add p v w :=
    (congrArg (fun u ↦ Θ ⟨f p, u⟩) ((mfderiv (𝓡 2) (𝓡 2) f p).map_add v w)).trans (h.map_add _ _ _)
  map_smul p c v :=
    (congrArg (fun u ↦ Θ ⟨f p, u⟩) ((mfderiv (𝓡 2) (𝓡 2) f p).map_smul c v)).trans
      (h.map_smul _ _ _)
  eq_zero p v hv := hinj p ((h.eq_zero _ _ hv).trans (map_zero _).symm)

omit [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 2) ∞ F'] in
/-- A map with a smooth left inverse has injective differentials. -/
theorem injective_mfderiv_of_leftInverse {f : F' → F} {g : F → F'}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g) (hgf : LeftInverse g f)
    (p : F') :
    Injective (mfderiv (𝓡 2) (𝓡 2) f p) := fun v w hvw ↦ by
  have h := mfderiv_comp p ((hg (f p)).mdifferentiableAt (by simp))
    ((hf p).mdifferentiableAt (by simp))
  rw [show g ∘ f = id from funext hgf, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).trans
    ((congrArg (mfderiv (𝓡 2) (𝓡 2) g (f p)) hvw).trans (DFunLike.congr_fun h w).symm)

omit [IsManifold (𝓡 2) ∞ F] in
/-- Where a map is the identity on a neighbourhood its tangent map is the identity. -/
theorem tangentMap_eq_self {f : F → F} {w : TangentBundle (𝓡 2) F} (h : f =ᶠ[𝓝 w.proj] id) :
    tangentMap (𝓡 2) (𝓡 2) f w = w := by
  obtain ⟨p, v⟩ := w
  have hfp : f p = p := h.self_of_nhds
  refine TotalSpace.ext hfp (heq_of_eq ?_)
  change mfderiv (𝓡 2) (𝓡 2) f p v = v
  rw [h.mfderiv_eq, mfderiv_id]
  rfl

/-- The turns of a coframing along a path of tangent vectors. -/
def turning (Θ : TangentBundle (𝓡 2) F → ℂ) (σ : ℝ → TangentBundle (𝓡 2) F) (a b : ℝ) : ℝ :=
  winding (Θ ∘ σ) a b

/-- Two coframings are homotopic through coframings that are fixed outside a compact set. -/
def CoframesHomotopic (Θ Θ' : TangentBundle (𝓡 2) F → ℂ) : Prop :=
  ∃ K : Set F, IsCompact K ∧ ∃ H : ℝ → TangentBundle (𝓡 2) F → ℂ,
    (Continuous fun x : ℝ × TangentBundle (𝓡 2) F ↦ H x.1 x.2) ∧ (∀ τ, IsCoframing (H τ)) ∧
      (∀ τ w, w.proj ∉ K → H τ w = H 0 w) ∧ H 0 = Θ ∧ H 1 = Θ'

namespace CoframesHomotopic

/-- Every coframing is homotopic to itself. -/
theorem refl (h : IsCoframing Θ) : CoframesHomotopic Θ Θ :=
  ⟨∅, isCompact_empty, fun _ ↦ Θ, h.continuous.comp continuous_snd, fun _ ↦ h,
    fun _ _ _ ↦ rfl, rfl, rfl⟩

/-- Homotopy of coframings is transitive. -/
theorem trans (h : CoframesHomotopic Θ Θ') (h' : CoframesHomotopic Θ' Θ'') :
    CoframesHomotopic Θ Θ'' := by
  obtain ⟨K, hK, H, hc, hH, hfix, h0, h1⟩ := h
  obtain ⟨K', hK', H', hc', hH', hfix', h0', h1'⟩ := h'
  refine ⟨K ∪ K', hK.union hK', fun τ w ↦
    if τ ≤ 1 / 2 then H (min (2 * τ) 1) w else H' (max (2 * τ - 1) 0) w, ?_, fun τ ↦ ?_,
    fun τ w hw ↦ ?_, ?_, ?_⟩
  · refine Continuous.if_le (hc.comp ((continuous_const.mul continuous_fst).min
      continuous_const |>.prodMk continuous_snd)) (hc'.comp (((continuous_const.mul
      continuous_fst).sub continuous_const).max continuous_const |>.prodMk continuous_snd))
      continuous_fst continuous_const fun x hx ↦ ?_
    have e0 : max (2 * x.1 - 1) 0 = 0 := max_eq_right (by linarith)
    have e1 : min (2 * x.1) 1 = 1 := min_eq_right (by linarith)
    simp [e0, e1, h1, h0']
  · by_cases hτ : τ ≤ 1 / 2
    · simpa only [hτ, if_true] using hH (min (2 * τ) 1)
    · simpa only [hτ, if_false] using hH' (max (2 * τ - 1) 0)
  · rw [mem_union, not_or] at hw
    simp only
    rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero, min_eq_left zero_le_one]
    split_ifs
    · exact hfix _ w hw.1
    · rw [hfix' _ w hw.2, h0', ← h1, hfix 1 w hw.1]
  · funext w
    simp [h0]
  · funext w
    norm_num [h1']

/-- Homotopic coframings turn equally along long pieces of a path both of whose ends run out of
every compact set. -/
theorem exists_turning_eq (h : CoframesHomotopic Θ Θ') {σ : ℝ → TangentBundle (𝓡 2) F}
    (hσ : Continuous σ) (hσ0 : ∀ t, (σ t).2 ≠ 0)
    (hprop : Tendsto (fun t ↦ (σ t).proj) (cocompact ℝ) (cocompact F)) :
    ∃ R, ∀ a b, a < -R → R < b → turning Θ' σ a b = turning Θ σ a b := by
  obtain ⟨K, hK, H, hc, hH, hfix, rfl, rfl⟩ := h
  obtain ⟨C, hC, hCK⟩ := mem_cocompact.1 (hprop (hK.compl_mem_cocompact))
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn continuousOn_id
  have hout : ∀ t : ℝ, R < |t| → (σ t).proj ∉ K := fun t ht ↦ hCK fun htC ↦
    ht.not_ge (by simpa using hR t htC)
  refine ⟨R, fun a b ha hb ↦ winding_eq_of_homotopy (H := fun τ t ↦ H τ (σ t))
    (hc.comp (continuous_fst.prodMk (hσ.comp continuous_snd)))
    (fun τ t ↦ (hH τ).ne_zero (hσ0 t)) (fun τ ↦ hfix τ _ (hout a ?_))
    (fun τ ↦ hfix τ _ (hout b ?_)) 1⟩
  · linarith [neg_le_abs a]
  · linarith [le_abs_self b]

/-- Homotopic coframings turn equally along closed paths. -/
theorem turning_eq (h : CoframesHomotopic Θ Θ') {σ : ℝ → TangentBundle (𝓡 2) F}
    (hσ : Continuous σ) (hσ0 : ∀ t, (σ t).2 ≠ 0) {a b : ℝ} (hloop : σ a = σ b) :
    turning Θ' σ a b = turning Θ σ a b := by
  obtain ⟨K, hK, H, hc, hH, hfix, rfl, rfl⟩ := h
  exact winding_eq_of_homotopy_loop (H := fun τ t ↦ H τ (σ t))
    (hc.comp (continuous_fst.prodMk (hσ.comp continuous_snd)))
    (fun τ t ↦ (hH τ).ne_zero (hσ0 t)) (fun τ ↦ by rw [hloop]) 1

end CoframesHomotopic

omit [IsManifold (𝓡 2) ∞ F] in
/-- The partial tangent maps of a smooth family of maps vary continuously. -/
theorem continuous_tangentMap_family [IsManifold (𝓡 2) ∞ F] {Φ : ℝ → F → F}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F ↦ Φ p.1 p.2) :
    Continuous fun x : ℝ × TangentBundle (𝓡 2) F ↦ tangentMap (𝓡 2) (𝓡 2) (Φ x.1) x.2 := by
  have heq : ∀ x : ℝ × TangentBundle (𝓡 2) F, tangentMap (𝓡 2) (𝓡 2) (Φ x.1) x.2 =
      tangentMap (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) (fun p : ℝ × F ↦ Φ p.1 p.2)
        ((equivTangentBundleProd 𝓘(ℝ) ℝ (𝓡 2) F).symm (⟨x.1, 0⟩, x.2)) := fun x ↦ by
    have h := tangentMap_comp_at (I := 𝓡 2) (I' := 𝓘(ℝ).prod (𝓡 2)) (I'' := 𝓡 2)
      (f := fun y : F ↦ (x.1, y)) (g := fun p : ℝ × F ↦ Φ p.1 p.2) x.2
      ((hΦ _).mdifferentiableAt (by simp)) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    rw [tangentMap_prod_right] at h
    exact h
  simp only [heq]
  refine (hΦ.continuous_tangentMap (by simp)).comp
    ((contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      (Continuous.prodMk ?_ continuous_snd))
  exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
    (continuous_fst.prodMk continuous_const)

/-- Pulling back along the last member of a compactly supported family of diffeomorphisms that
starts at the identity gives a homotopic coframing. -/
theorem coframesHomotopic_comp_tangentMap (hΘ : IsCoframing Θ) {Φ Ψ : ℝ → F → F} {K : Set F}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F ↦ Φ p.1 p.2)
    (hΨ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F ↦ Ψ p.1 p.2)
    (hinv : ∀ t, LeftInverse (Ψ t) (Φ t)) (h0 : ∀ x, Φ 0 x = x) (hK : IsCompact K)
    (hKc : IsClosed K) (hfix : ∀ t, ∀ x ∉ K, Φ t x = x) :
    CoframesHomotopic Θ (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Φ 1)) := by
  have hmem : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (Φ t) ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ (Ψ t) := fun t ↦
    ⟨hΦ.comp (contMDiff_const.prodMk contMDiff_id), hΨ.comp (contMDiff_const.prodMk contMDiff_id)⟩
  refine ⟨K, hK, fun t ↦ Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Φ t),
    hΘ.continuous.comp (continuous_tangentMap_family hΦ),
    fun t ↦ hΘ.comp_tangentMap (hmem t).1
      (injective_mfderiv_of_leftInverse (hmem t).1 (hmem t).2 (hinv t)), fun t w hw ↦ ?_, ?_, rfl⟩
  · have hev : ∀ s, Φ s =ᶠ[𝓝 w.proj] id := fun s ↦
      eventually_of_mem (hKc.isOpen_compl.mem_nhds hw) fun x hx ↦ hfix s x hx
    simp only [comp_apply, tangentMap_eq_self (hev t), tangentMap_eq_self (hev 0)]
  · funext w
    exact congrArg Θ (tangentMap_eq_self (.of_forall h0))

open scoped Classical in
/-- The turns of the quotient of two coframings along long pieces of a path whose ends run out of
every compact set; it is zero if they do not settle. -/
def relTurning (Θ Θ₀ : TangentBundle (𝓡 2) F → ℂ) (σ : ℝ → TangentBundle (𝓡 2) F) : ℝ :=
  if h : ∃ x, ∃ R, ∀ a b, a < -R → R < b → turning Θ σ a b - turning Θ₀ σ a b = x then h.choose
  else 0

omit [IsManifold (𝓡 2) ∞ F] in
/-- A value reached on all long pieces is the relative turning. -/
theorem relTurning_eq {σ : ℝ → TangentBundle (𝓡 2) F} {x R : ℝ}
    (h : ∀ a b, a < -R → R < b → turning Θ σ a b - turning Θ₀ σ a b = x) :
    relTurning Θ Θ₀ σ = x := by
  have hex : ∃ x, ∃ R, ∀ a b, a < -R → R < b → turning Θ σ a b - turning Θ₀ σ a b = x :=
    ⟨x, R, h⟩
  rw [relTurning, dif_pos hex]
  obtain ⟨R', hR'⟩ := hex.choose_spec
  set c := max |R| |R'| + 1
  have h1 := h (-c) c (by linarith [le_abs_self R, le_max_left |R| |R'|])
    (by linarith [le_abs_self R, le_max_left |R| |R'|])
  have h2 := hR' (-c) c (by linarith [le_abs_self R', le_max_right |R| |R'|])
    (by linarith [le_abs_self R', le_max_right |R| |R'|])
  rw [← h2, h1]

omit [IsManifold (𝓡 2) ∞ F] in
/-- Coframings with equal turns on all long pieces of a path have equal relative turnings. -/
theorem relTurning_congr {σ : ℝ → TangentBundle (𝓡 2) F} {R : ℝ}
    (hR : ∀ a b, a < -R → R < b → turning Θ' σ a b = turning Θ σ a b) :
    relTurning Θ' Θ₀ σ = relTurning Θ Θ₀ σ := by
  by_cases hex : ∃ x, ∃ R, ∀ a b, a < -R → R < b → turning Θ σ a b - turning Θ₀ σ a b = x
  · obtain ⟨x, R', hR'⟩ := hex
    rw [relTurning_eq hR']
    exact relTurning_eq (R := max R R') fun a b ha hb ↦ by
      rw [hR a b (by linarith [le_max_left R R']) (by linarith [le_max_left R R'])]
      exact hR' a b (by linarith [le_max_right R R']) (by linarith [le_max_right R R'])
  · rw [relTurning, relTurning, dif_neg hex, dif_neg fun ⟨x, R', hR'⟩ ↦ hex ⟨x, max R R',
      fun a b ha hb ↦ by
        rw [← hR a b (by linarith [le_max_left R R']) (by linarith [le_max_left R R'])]
        exact hR' a b (by linarith [le_max_right R R']) (by linarith [le_max_right R R'])⟩]

/-- Homotopic coframings have the same relative turning along a path whose ends run out of every
compact set. -/
theorem CoframesHomotopic.relTurning_eq (h : CoframesHomotopic Θ Θ')
    {σ : ℝ → TangentBundle (𝓡 2) F} (hσ : Continuous σ) (hσ0 : ∀ t, (σ t).2 ≠ 0)
    (hprop : Tendsto (fun t ↦ (σ t).proj) (cocompact ℝ) (cocompact F)) :
    relTurning Θ' Θ₀ σ = relTurning Θ Θ₀ σ := by
  obtain ⟨R, hR⟩ := h.exists_turning_eq hσ hσ0 hprop
  exact relTurning_congr hR

end CobordismLow
