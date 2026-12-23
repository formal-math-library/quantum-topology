/-
Families of germs made in a normed space and retracted to the manifold.
-/
import Canon.Bridge.Proofs.Skein.GermClass
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# Retracted families of germs

Let `j` be a map of `M` into a normed space with a left inverse `π` near an open set `U`.  A
smooth periodic family of maps of the strip into the normed space whose cores lie in `j '' U`
gives, after squashing the width, a family of maps into `M` with the same cores and with the
differentials along the cores pulled back through `j`.

## Main definitions and results

* `Skein.OtherBridge.coreVel`, `Skein.OtherBridge.coreWidth`: the two derivatives along a core.
* `Skein.OtherBridge.isBandGerm_of_linearIndependent`: a criterion for germs.
* `Skein.OtherBridge.exists_retracted_family`: the retracted family.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of the core of a germ. -/
def coreVel {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) (s : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((1 : ℝ), (0 : ℝ))

/-- The derivative of a germ across its core. -/
def coreWidth {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) (s : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((0 : ℝ), (1 : ℝ))

/-- The differential at a core point is injective exactly when velocity and width are
independent. -/
theorem injective_mfderiv_iff_linearIndependent {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n)
    (s : ℝ) : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)) ↔
      LinearIndependent ℝ ![coreVel (I := I) b i s, coreWidth (I := I) b i s] := by
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)
  show Injective D ↔ LinearIndependent ℝ ![D (1, 0), D (0, 1)]
  rw [LinearIndependent.pair_iff]
  have hsplit : ∀ x y : ℝ, D (x, y) = x • D (1, 0) + y • D (0, 1) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  constructor
  · intro hD x y hxy
    have := hD (a₁ := (x, y)) (a₂ := 0) (by rw [map_zero, hsplit, hxy])
    simpa using this
  · intro hD
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    obtain ⟨rfl, rfl⟩ := hD x y (by rw [← hsplit, hxy])
    rfl

/-- Smooth periodic maps with embedded interior cores and independent velocities and widths are
germs of bands. -/
theorem isBandGerm_of_linearIndependent {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) (hper : ∀ i s t, b i (s + 1, t) = b i (s, t))
    (hind : ∀ i s, LinearIndependent ℝ ![coreVel (I := I) b i s, coreWidth (I := I) b i s])
    (hinj : ∀ i j s s', b i (s, 0) = b j (s', 0) → i = j ∧ ∃ k : ℤ, s' = s + k)
    (hint : ∀ i s, I.IsInteriorPoint (b i (s, 0))) : IsBandGerm I b :=
  ⟨hsm, hper, fun i s => (injective_mfderiv_iff_linearIndependent b i s).2 (hind i s), hinj, hint⟩

/-- Velocity and width of a germ are independent. -/
theorem linearIndependent_core {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) (i : Fin n)
    (s : ℝ) : LinearIndependent ℝ ![coreVel (I := I) b i s, coreWidth (I := I) b i s] :=
  (injective_mfderiv_iff_linearIndependent b i s).1 (hb.2.2.1 i s)

/-- The squash of the width to the interval `[-δ, δ]`, with derivative `1` at zero. -/
def squash (δ a : ℝ) : ℝ :=
  a / Real.sqrt (1 + (a / δ) ^ 2)

@[simp]
theorem squash_zero (δ : ℝ) : squash δ 0 = 0 := by simp [squash]

/-- The squash is smooth. -/
theorem contDiff_squash (δ : ℝ) : ContDiff ℝ ∞ (squash δ) := by
  refine contDiff_id.div ((contDiff_const.add ((contDiff_id.div_const δ).pow 2)).sqrt
    fun a => ?_) fun a => ?_
  · exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  · exact (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).ne'

/-- The squash takes values of size at most `δ`. -/
theorem abs_squash_le {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : |squash δ a| ≤ δ := by
  have h : |a / δ| ≤ Real.sqrt (1 + (a / δ) ^ 2) := Real.abs_le_sqrt (by linarith)
  have hs : 0 < Real.sqrt (1 + (a / δ) ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  rw [squash, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ] at h
  linarith

/-- The derivative of the squash at zero is one. -/
theorem hasDerivAt_squash_zero (δ : ℝ) : HasDerivAt (squash δ) 1 0 := by
  have h1 : HasDerivAt (fun a : ℝ => Real.sqrt (1 + (a / δ) ^ 2)) 0 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).div_const δ).pow 2).const_add 1).sqrt (by simp)
    simpa using this
  exact ((hasDerivAt_id (0 : ℝ)).fun_div h1 (by simp)).congr_deriv (by simp)

/-- The squash of the width coordinate has the identity as derivative on the core. -/
theorem hasFDerivAt_squash (δ s : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1, squash δ q.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (s, 0) := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, (0 : ℝ)))).prodMk
    (((hasDerivAt_squash_zero δ).hasFDerivAt).comp ((s, 0) : ℝ × ℝ)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, (0 : ℝ)))))
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  simp

/-- A periodic map which sends the core over the unit interval of parameters into an open set
sends a uniform neighbourhood of the core there. -/
theorem exists_pos_forall_mem {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (G : Fin n → ℝ × ℝ × ℝ → Y) (hG : ∀ i, Continuous (G i))
    (hper : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ s a, G i (v, s + 1, a) = G i (v, s, a)) {W : Set Y} (hW : IsOpen W)
    (h0 : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ s, G i (v, s, 0) ∈ W) :
    ∃ δ > 0, ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ s a, |a| ≤ δ → G i (v, s, a) ∈ W := by
  have key : ∀ i, ∃ δ > 0, ∀ v ∈ Icc (0 : ℝ) 1, ∀ s a, |a| ≤ δ → G i (v, s, a) ∈ W := by
    intro i
    set K₀ : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ {0}) with hK₀
    obtain ⟨δ, hδ, hδsub⟩ :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton) :
        IsCompact K₀).exists_thickening_subset_open (hW.preimage (hG i))
        (by rintro ⟨v, s, a⟩ ⟨hv, -, rfl⟩; exact h0 i v hv s)
    refine ⟨δ / 2, by positivity, fun v hv s a ha => ?_⟩
    have hp : Periodic (fun s => G i (v, s, a)) 1 := fun s => hper i v hv s a
    rw [show G i (v, s, a) = G i (v, Int.fract s, a) from (hp.sub_int_mul_eq ⌊s⌋).symm.trans
      (by simp only [mul_one, Int.self_sub_floor])]
    refine hδsub (Metric.mem_thickening_iff.2 ⟨(v, Int.fract s, 0),
      ⟨hv, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩, ?_⟩)
    have hd : dist ((v, Int.fract s, a) : ℝ × ℝ × ℝ) (v, Int.fract s, 0) = |a| := by
      simp [Prod.dist_eq]
    rw [hd]
    linarith
  choose δ hδ h using key
  obtain ⟨δ₀, hδ₀, hle⟩ := NormalBand.exists_pos_forall_le δ hδ
  exact ⟨δ₀, hδ₀, fun i v hv s a ha => h i v hv s a (ha.trans (hle i))⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A left inverse near a point undoes the differential there. -/
theorem mfderiv_leftInverse_apply {j : M → V} {π : V → M} {W : Set V} {U : Set M}
    (hj : ContMDiff I 𝓘(ℝ, V) ∞ j) (hU : IsOpen U) (hW : IsOpen W)
    (hπ : ContMDiffOn 𝓘(ℝ, V) I ∞ π W) (hjW : j '' U ⊆ W) (hπj : ∀ x ∈ U, π (j x) = x) {x : M}
    (hx : x ∈ U) (v : E) :
    mfderiv 𝓘(ℝ, V) I π (j x) (mfderiv I 𝓘(ℝ, V) j x v) = v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, V) I π (j x) :=
    ((hπ.contMDiffAt (hW.mem_nhds (hjW ⟨x, hx, rfl⟩)))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ, V) j x := hj.mdifferentiableAt (by simp)
  have e : π ∘ j =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx] with y hy using hπj y hy
  have h3 := mfderiv_comp x h1 h2
  rw [e.mfderiv_eq, mfderiv_id] at h3
  exact (DFunLike.congr_fun h3 v).symm

omit [IsManifold I ∞ M] in
/-- **The retracted family.**  Squashing the width and composing with the left inverse turns a
family of maps of the strip into the normed space into one of `M`, with the same cores; where
the differential on the core is `mfderiv j` after a linear map, it becomes that linear map. -/
theorem exists_retracted_family {j : M → V} {π : V → M} {W : Set V} {U : Set M}
    (hj : ContMDiff I 𝓘(ℝ, V) ∞ j) (hU : IsOpen U) (hW : IsOpen W)
    (hπ : ContMDiffOn 𝓘(ℝ, V) I ∞ π W) (hjW : j '' U ⊆ W) (hπj : ∀ x ∈ U, π (j x) = x) {n : ℕ}
    (G : Fin n → ℝ × ℝ × ℝ → V) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hper : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ s a, G i (v, s + 1, a) = G i (v, s, a)) (x : ℝ → Fin n → ℝ → M)
    (hx : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ s, x v i s ∈ U ∧ G i (v, s, 0) = j (x v i s)) :
    ∃ δ > 0, ∃ Φ : ℝ → Fin n → ℝ × ℝ → M,
      (∀ u i s a, Φ u i (s, a) = π (G i (Real.smoothTransition u, s, squash δ a))) ∧
      (∀ u i s a, G i (Real.smoothTransition u, s, squash δ a) ∈ W) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2) ∧
      (∀ u i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (Φ u i)) ∧
      (∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a)) ∧
      (∀ u i s, Φ u i (s, 0) = x (Real.smoothTransition u) i s) ∧
      ∀ (u : ℝ) (i : Fin n) (s : ℝ) (A : ℝ × ℝ →L[ℝ] E) (D : ℝ × ℝ →L[ℝ] V),
        (∀ z, D z = mfderiv I 𝓘(ℝ, V) j (x (Real.smoothTransition u) i s) (A z)) →
        HasFDerivAt (fun q : ℝ × ℝ => G i (Real.smoothTransition u, q)) D (s, 0) →
        ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ u i) (s, 0) z = A z := by
  have hT : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_forall_mem G (fun i => (hG i).continuous) hper hW
    fun i v hv s => (hx i v hv s).2 ▸ hjW ⟨_, (hx i v hv s).1, rfl⟩
  have hmem' : ∀ u i s a, G i (Real.smoothTransition u, s, squash δ a) ∈ W := fun u i s a =>
    hmem i _ (hT u) s _ (abs_squash_le hδ a)
  refine ⟨δ, hδ, fun u i p => π (G i (Real.smoothTransition u, p.1, squash δ p.2)),
    fun _ _ _ _ => rfl, hmem', fun i => ?_, fun u i => ?_, fun u i s a => ?_, fun u i s => ?_,
    fun u i s A D hD hGD z => ?_⟩
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        G i (Real.smoothTransition p.1, p.2.1, squash δ p.2.2) := by
      have := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
      have := contDiff_squash δ
      have := hG i
      fun_prop
    exact hπ.comp_contMDiff h.contMDiff fun p => hmem' _ _ _ _
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => G i (Real.smoothTransition u, p.1, squash δ p.2) := by
      have := contDiff_squash δ
      have := hG i
      fun_prop
    exact hπ.comp_contMDiff h.contMDiff fun p => hmem' _ _ _ _
  · exact congrArg π (hper i _ (hT u) s _)
  · show π (G i (Real.smoothTransition u, s, squash δ 0)) = _
    rw [squash_zero, (hx i _ (hT u) s).2, hπj _ (hx i _ (hT u) s).1]
  · set y := x (Real.smoothTransition u) i s with hy
    obtain ⟨hyU, hGy⟩ := hx i _ (hT u) s
    have hcomp : HasFDerivAt (fun q : ℝ × ℝ => G i (Real.smoothTransition u, q.1, squash δ q.2))
        D (s, 0) := by
      have hGD' : HasFDerivAt (fun q : ℝ × ℝ => G i (Real.smoothTransition u, q)) D
          (s, squash δ 0) := by rwa [squash_zero]
      exact hGD'.comp (f := fun q : ℝ × ℝ => (q.1, squash δ q.2)) _ (hasFDerivAt_squash δ s)
    have h1 : MDifferentiableAt 𝓘(ℝ, V) I π
        (G i (Real.smoothTransition u, s, squash δ 0)) :=
      (hπ.contMDiffAt (hW.mem_nhds (hmem' u i s 0))).mdifferentiableAt (by simp)
    have h3 := (HasMFDerivAt.comp (g := π) (f := fun p : ℝ × ℝ =>
        G i (Real.smoothTransition u, p.1, squash δ p.2)) ((s, 0) : ℝ × ℝ) h1.hasMFDerivAt
        hcomp.hasMFDerivAt).mfderiv
    refine (DFunLike.congr_fun h3 z).trans ?_
    show mfderiv 𝓘(ℝ, V) I π (G i (Real.smoothTransition u, s, squash δ 0)) (D z) = A z
    rw [squash_zero, hGy, hD z]
    exact mfderiv_leftInverse_apply hj hU hW hπ hjW hπj hyU (A z)

end Skein.OtherBridge
