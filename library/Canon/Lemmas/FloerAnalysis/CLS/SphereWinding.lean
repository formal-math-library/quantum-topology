/-
The number of turns of a sphere in a symmetric product about the divisor of a point, and of a disc
with a sphere attached.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.TRI.DiscWinding
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SphereHomotopy

/-!
# Spheres and the divisor of a point

Let `q : S^d → X` be a quotient map whose fibres are the orbits of the permutations of the entries
and `w` a point of the surface `S`.  A section of the lines of the divisor of `w` over the disc that
is folded to a sphere in `X` turns, along the boundary circle, in the line over one point; the
number of turns is the intersection number of the sphere with the divisor.  Homotopic spheres turn
equally often, and a disc with a sphere attached turns as often as the two together.

## Main results

* `FloerAnalysis.exists_hasSphereTurns`, `FloerAnalysis.HasSphereTurns.unique`: every sphere has
  exactly one number of turns.
* `FloerAnalysis.HasSphereTurns.of_homotopic`: homotopic spheres.
* `FloerAnalysis.HasDiscWinding.attachToDisc`: a disc with a sphere attached.
-/

noncomputable section

namespace FloerAnalysis

open Complex Metric Set Filter HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.DivisorLift
open HeegaardFloer.SphereSplicing OnePoint
open scoped Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
  {q : (Fin d → S) → X} {w : S} {n m : ℤ}

/-- `G` is a section along `f` over `K` of the lines of the divisor of `w`. -/
def IsSectionOver (q : (Fin d → S) → X) (w : S) {E : Type*} [TopologicalSpace E] (f : E → X)
    (K : Set E) (G : E → Fin (d + 1) → ℂ) : Prop :=
  ContinuousOn G K ∧ ∀ z ∈ K, ∀ p, q p = f z → ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p

section Sections

variable {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E'] {f : E → X} {f' : E' → X}
  {K : Set E} {K' : Set E'} {G : E → Fin (d + 1) → ℂ} {G' : E' → Fin (d + 1) → ℂ}

/-- A section has no zeros. -/
theorem IsSectionOver.ne_zero (h : IsSectionOver q w f K G) (hq : Function.Surjective q) {z : E}
    (hz : z ∈ K) : G z ≠ 0 := by
  obtain ⟨p, hp⟩ := hq (f z)
  obtain ⟨a, ha, hG⟩ := h.2 z hz p hp
  exact hG ▸ smul_ne_zero ha (coordVec_ne_zero w p)

/-- Two sections along one map differ by a function without zeros. -/
theorem IsSectionOver.exists_ratio (h : IsSectionOver q w f K G) (h' : IsSectionOver q w f' K' G')
    (hq : Function.Surjective q) {g : E' → E} (hg : ContinuousOn g K') (hgK : MapsTo g K' K)
    (hf : ∀ z ∈ K', f' z = f (g z)) :
    ∃ a : E' → ℂ, ContinuousOn a K' ∧ ∀ z ∈ K', a z ≠ 0 ∧ G' z = a z • G (g z) := by
  have hne {z} (hz : z ∈ K') : G (g z) ≠ 0 := h.ne_zero hq (hgK hz)
  refine ⟨fun z => pairing (G (g z)) (G' z) / pairing (G (g z)) (G (g z)), ?_, fun z hz => ?_⟩
  · have hi {F : E' → Fin (d + 1) → ℂ} (hF : ContinuousOn F K') (i) :
        ContinuousOn (fun z => F z i) K' := (continuous_apply i).comp_continuousOn hF
    have hG := h.1.comp hg hgK
    exact ContinuousOn.div (continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (hi hG i)).mul (hi h'.1 i))
      (continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (hi hG i)).mul (hi hG i))
      fun z hz => pairing_self_ne_zero (hne hz)
  · obtain ⟨p, hp⟩ := hq (f' z)
    obtain ⟨α, hα, hGα⟩ := h.2 _ (hgK hz) p (hp.trans (hf z hz))
    obtain ⟨β, hβ, hGβ⟩ := h'.2 z hz p hp
    have hrel : G' z = (β / α) • G (g z) := by rw [hGα, hGβ, smul_smul, div_mul_cancel₀ β hα]
    beta_reduce
    rw [hrel, pairing_smul_div (hne hz)]
    exact ⟨div_ne_zero hβ hα, rfl⟩

end Sections

/-- The number `n` of turns of the sphere `T` about the divisor of `w`: a section over the disc that
is folded to the sphere, with the circle in the point at infinity, turns `n` times in the line
there. -/
def HasSphereTurns (q : (Fin d → S) → X) (w : S) (T : OnePoint ℂ → X) (n : ℤ) : Prop :=
  ∃ G, IsSectionOver q w (fun z => T (blow 1 1 z)) (closedBall 0 1) G ∧
    ∃ a : ℂ → ℂ, (∀ z ∈ sphere (0 : ℂ) 1, G z = a z • G 1) ∧ HasWinding a n

/-- The circle is folded to the point at infinity. -/
theorem blow_eq_infty {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : blow 1 1 z = ∞ :=
  if_neg (by simp [mem_sphere_zero_iff_norm.1 hz])

/-- A sphere has at most one number of turns. -/
theorem HasSphereTurns.unique (hq : Function.Surjective q) {T : OnePoint ℂ → X}
    (hn : HasSphereTurns q w T n) (hm : HasSphereTurns q w T m) : n = m := by
  obtain ⟨G, hG, a, ha, hn⟩ := hn
  obtain ⟨G', hG', a', ha', hm⟩ := hm
  obtain ⟨r, hr, hr'⟩ := hG.exists_ratio hG' hq continuousOn_id (mapsTo_id _) fun _ _ => rfl
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h2 : HasWinding (fun z => a' z * r 1) (m + 0) := hm.mul (hasWinding_const (hr' 1 h1).1)
  have h3 : HasWinding (fun z => r z * a z) (0 + n) :=
    (hasWinding_zero_of_forall_ne_zero hr fun z hz => (hr' z hz).1).mul hn
  have h4 := h2.unique (h3.congr fun z hz => ?_)
  · omega
  · have hz' := mem_sphere_zero_iff_norm.2 hz
    refine smul_left_injective ℂ (hG.ne_zero hq h1) ?_
    exact (mul_smul _ _ _).trans ((congrArg _ (ha z hz').symm).trans
      ((hr' z (sphere_subset_closedBall hz')).2.symm.trans ((ha' z hz').trans
        ((congrArg _ (hr' 1 h1).2).trans (mul_smul _ _ _).symm))))

/-! ### Discs with a sphere attached -/

variable {c : ℂ} {ρ : ℝ} {z : ℂ}

/-- The unit disc without a small disc about `c`. -/
def ringAbout (c : ℂ) (ρ : ℝ) : Set ℂ := closedBall 0 1 ∩ {z | ρ / 2 ≤ ‖z - c‖}

/-- The disc of radius `ρ` about `c` without its inner half is squeezed onto the whole disc. -/
def squeezeAbout (c : ℂ) (ρ : ℝ) (z : ℂ) : ℂ := c + min 1 (2 - ρ / ‖z - c‖) • (z - c)

/-- Off the disc of radius `ρ` nothing moves. -/
theorem squeezeAbout_of_le (hz : ρ ≤ ‖z - c‖) : squeezeAbout c ρ z = z := by
  have h : ρ / ‖z - c‖ ≤ 1 := div_le_one_of_le₀ hz (norm_nonneg _)
  rw [squeezeAbout, min_eq_left (by linarith), one_smul, add_sub_cancel]

/-- The squeezing is continuous off the centre. -/
theorem continuousOn_squeezeAbout (hρ : 0 < ρ) :
    ContinuousOn (squeezeAbout c ρ) (ringAbout c ρ) :=
  continuousOn_const.add (((continuous_const.min continuous_id).comp_continuousOn
    (continuousOn_const.sub (continuousOn_const.div (Continuous.continuousOn (by fun_prop))
      fun _ hz => ((half_pos hρ).trans_le hz.2).ne'))).smul (Continuous.continuousOn (by fun_prop)))

/-- The squeezing stays in the unit disc. -/
theorem mapsTo_squeezeAbout (hρ : 0 < ρ) (hc : ‖c‖ + ρ < 1) :
    MapsTo (squeezeAbout c ρ) (ringAbout c ρ) (closedBall 0 1) := fun z hz => by
  have hpos : 0 < ‖z - c‖ := (half_pos hρ).trans_le hz.2
  rcases le_or_gt ρ ‖z - c‖ with h | h
  · rw [squeezeAbout_of_le h]
    exact hz.1
  · have h1 : 1 < ρ / ‖z - c‖ := (one_lt_div hpos).2 h
    have h2 : ρ / ‖z - c‖ ≤ 2 := (div_le_iff₀ hpos).2 (by linarith [hz.2.out])
    have h3 : ‖min 1 (2 - ρ / ‖z - c‖) • (z - c)‖ ≤ 1 * ‖z - c‖ := by
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [min_eq_right (by linarith), Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    exact mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (by linarith))

/-- The segments from the small circle to the unit circle. -/
theorem segment_mem_ringAbout (hρ : 0 < ρ) (hc : ‖c‖ + ρ < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : ‖z‖ = 1) : (1 - s) • (c + (ρ / 2) • z) + s • z ∈ ringAbout c ρ := by
  have h1 : c + (ρ / 2) • z ∈ closedBall (0 : ℂ) 1 := by
    refine mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_)
    rw [norm_smul, hz, Real.norm_of_nonneg (by linarith)]
    linarith
  refine ⟨convex_closedBall (0 : ℂ) 1 h1 (mem_closedBall_zero_iff.2 hz.le) (sub_nonneg.2 hs.2)
    hs.1 (sub_add_cancel 1 s), ?_⟩
  have h2 : (1 - s) • (c + (ρ / 2) • z) + s • z - c = ((1 - s) * (ρ / 2) + s) • z - s • c := by
    module
  have h3 := norm_sub_norm_le (((1 - s) * (ρ / 2) + s) • z) (s • c)
  rw [norm_smul, norm_smul, hz, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.2 hs.2) (half_pos hρ).le) hs.1), ← h2] at h3
  refine le_trans ?_ h3
  nlinarith [hs.1, mul_le_mul_of_nonneg_left hc.le hs.1, mul_nonneg hs.1 hρ.le]

/-- A function without zeros turns equally often along the two circles about the ring. -/
theorem exists_hasWinding_ringAbout (hρ : 0 < ρ) (hc : ‖c‖ + ρ < 1) {a : ℂ → ℂ}
    (ha : ContinuousOn a (ringAbout c ρ)) (hne : ∀ z ∈ ringAbout c ρ, a z ≠ 0) :
    ∃ k, HasWinding (fun z => a (c + (ρ / 2) • z)) k ∧ HasWinding a k := by
  have hmem : MapsTo (fun x : ℝ × ℂ => (1 - x.1) • (c + (ρ / 2) • x.2) + x.1 • x.2)
      (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) (ringAbout c ρ) := fun x hx =>
    segment_mem_ringAbout hρ hc hx.1 (mem_sphere_zero_iff_norm.1 hx.2)
  have hc' : ContinuousOn (fun x : ℝ × ℂ => a ((1 - x.1) • (c + (ρ / 2) • x.2) + x.1 • x.2))
      (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) := ha.comp (Continuous.continuousOn (by fun_prop)) hmem
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨k, hk⟩ := exists_hasWinding (g := fun z => a (c + (ρ / 2) • z))
    (ha.comp (Continuous.continuousOn (by fun_prop)) fun z hz => by
      simpa using hmem (x := (0, z)) ⟨h0, hz⟩) fun z hz => hne _ (by
      simpa using hmem (x := (0, z)) ⟨h0, mem_sphere_zero_iff_norm.2 hz⟩)
  refine ⟨k, hk, ?_⟩
  have h := MultiplicityUnique.hasWinding_of_homotopy
    (F := fun s z => a ((1 - s) • (c + (ρ / 2) • z) + s • z)) hc'
    (fun s hs z hz => hne _ (hmem (x := (s, z)) ⟨hs, mem_sphere_zero_iff_norm.2 hz⟩))
    (hk.congr fun z _ => by simp)
  exact h.congr fun z _ => by simp

/-- The map `f` of the disc with the sphere `T` attached at `c`. -/
def attachToDisc (f : ℂ → X) (T : OnePoint ℂ → X) (c : ℂ) (ρ : ℝ) (z : ℂ) : X :=
  StripRep.attachSphere (fun p => f (equivRealProd.symm p)) T (equivRealProd c) ρ (equivRealProd z)

/-- Off the small disc it is `f` after the squeezing. -/
theorem attachToDisc_of_le {f : ℂ → X} {T : OnePoint ℂ → X} (hρ : 0 < ρ) (hz : ρ / 2 ≤ ‖z - c‖) :
    attachToDisc f T c ρ z = f (squeezeAbout c ρ z) := by
  simp only [attachToDisc, StripRep.attachSphere, Equiv.symm_apply_apply]
  split_ifs with h1
  · rw [squeezeAbout_of_le h1]
  · have h : 1 < ρ / ‖z - c‖ := (one_lt_div ((half_pos hρ).trans_le hz)).2 (not_le.1 h1)
    rw [squeezeAbout, min_eq_right (by linarith)]
    congr 1
    apply Complex.ext <;> simp [equivRealProd_symm_apply]

/-- On the small disc it is the sphere. -/
theorem attachToDisc_of_ge {f : ℂ → X} {T : OnePoint ℂ → X} (hρ : 0 < ρ) (hT : T ∞ = f c)
    (hz : ‖z - c‖ ≤ ρ / 2) : attachToDisc f T c ρ z = T (blow (ρ / 2) 1 (z - c)) := by
  rcases hz.lt_or_eq with h | h
  · simp only [attachToDisc, StripRep.attachSphere, Equiv.symm_apply_apply]
    rw [if_neg (by linarith), if_neg h.not_ge, blow, if_pos (by linarith), one_mul]
  · have h1 : ρ / (ρ / 2) = 2 := by field_simp
    rw [attachToDisc_of_le hρ h.ge, blow, if_neg (by simp [h]), hT, squeezeAbout, h, h1]
    simp

/-- Sections along the disc and along the disc with a sphere attached, off the small disc. -/
theorem IsSectionOver.exists_ratio_attachToDisc {f : ℂ → X} {T : OnePoint ℂ → X}
    {G G₀ : ℂ → Fin (d + 1) → ℂ} (hq : Function.Surjective q) (hρ : 0 < ρ) (hc : ‖c‖ + ρ < 1)
    (h : IsSectionOver q w f (closedBall 0 1) G₀)
    (h' : IsSectionOver q w (attachToDisc f T c ρ) (closedBall 0 1) G) :
    ∃ a : ℂ → ℂ, ContinuousOn a (ringAbout c ρ) ∧
      ∀ z ∈ ringAbout c ρ, a z ≠ 0 ∧ G z = a z • G₀ (squeezeAbout c ρ z) :=
  h.exists_ratio (K' := ringAbout c ρ)
    ⟨h'.1.mono inter_subset_left, fun z hz => h'.2 z hz.1⟩ hq (continuousOn_squeezeAbout hρ)
    (mapsTo_squeezeAbout hρ hc) fun _ hz => attachToDisc_of_le hρ hz.2

/-- Over the small disc a section along the disc with a sphere attached goes about the sphere. -/
theorem IsSectionOver.hasSphereTurns_of_attachToDisc {f : ℂ → X} {T : OnePoint ℂ → X}
    {G : ℂ → Fin (d + 1) → ℂ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ < 1) (hT : T ∞ = f c)
    (h : IsSectionOver q w (attachToDisc f T c ρ) (closedBall 0 1) G) {a : ℂ → ℂ}
    {v : Fin (d + 1) → ℂ} (ha : ∀ z ∈ sphere (0 : ℂ) 1, a (c + (ρ / 2) • z) ≠ 0 ∧
      G (c + (ρ / 2) • z) = a (c + (ρ / 2) • z) • v)
    (hm : HasWinding (fun z => a (c + (ρ / 2) • z)) m) : HasSphereTurns q w T m := by
  have hmem : MapsTo (fun z : ℂ => c + (ρ / 2) • z) (closedBall 0 1) (closedBall 0 1) :=
    fun z hz => mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [mem_closedBall_zero_iff.1 hz]))
  have h1 := ha 1 (by simp)
  refine ⟨fun z => G (c + (ρ / 2) • z), ⟨h.1.comp (Continuous.continuousOn (by fun_prop)) hmem,
    fun z hz p hp => h.2 _ (hmem hz) p (hp.trans ?_)⟩, fun z => a (c + (ρ / 2) • z) *
      (a (c + (ρ / 2) • 1))⁻¹, fun z hz => ?_, ?_⟩
  · have h2 : ‖(ρ / 2) • z‖ ≤ ρ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [mem_closedBall_zero_iff.1 hz]
    rw [attachToDisc_of_ge hρ hT (by simpa using h2), add_sub_cancel_left,
      ← blow_div (half_pos hρ)]
    congr 2
    rw [Complex.real_smul, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (half_pos hρ).ne')]
  · beta_reduce
    rw [(ha z hz).2, h1.2, smul_smul, inv_mul_cancel_right₀ h1.1]
  · simpa using hm.mul (hasWinding_const (inv_ne_zero h1.1))

variable [TopologicalSpace X]

/-- A disc with a sphere attached is continuous. -/
theorem continuousOn_attachToDisc {f : ℂ → X} (hf : ContinuousOn f (closedBall 0 1))
    {T : C(OnePoint ℂ, X)} (hρ : 0 < ρ) (hc : ‖c‖ + ρ < 1) (hT : T ∞ = f c) :
    ContinuousOn (attachToDisc f T c ρ) (closedBall 0 1) := by
  have h1 : ContinuousOn (attachToDisc f T c ρ) (closedBall c (ρ / 2)) := by
    refine ContinuousOn.congr (f := fun z => T (blow (ρ / 2) 1 (z - c))) (Continuous.continuousOn
      (T.continuous.comp (continuousOn_blow.comp_continuous (f := fun z : ℂ => (ρ / 2, (1 : ℝ),
        z - c)) (by fun_prop) fun _ => half_pos hρ))) fun z hz => attachToDisc_of_ge hρ hT (by
          simpa [dist_eq_norm] using hz)
  refine (((hf.comp (continuousOn_squeezeAbout hρ) (mapsTo_squeezeAbout hρ hc)).congr fun z hz =>
    attachToDisc_of_le hρ hz.2).union_of_isClosed h1 (isClosed_closedBall.inter
      (isClosed_le continuous_const (by fun_prop))) isClosed_closedBall).mono fun z hz => ?_
  rcases le_total (ρ / 2) ‖z - c‖ with h | h
  · exact Or.inl ⟨hz, h⟩
  · exact Or.inr (by simpa [dist_eq_norm] using h)

/-! ### Turns -/

variable [T2Space S]

/-- Every continuous sphere has a number of turns. -/
theorem exists_hasSphereTurns (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (T : C(OnePoint ℂ, X)) : ∃ n, HasSphereTurns q w T n := by
  obtain ⟨G, hG⟩ : ∃ G, IsSectionOver q w (fun z => T (blow 1 1 z)) (closedBall 0 1) G :=
    exists_lift w hq hfib (isCompact_closedBall (0 : ℂ) 1) (fun z hz t ht =>
      (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem (mem_closedBall_self zero_le_one) hz ht)
      (Continuous.continuousOn (T.continuous.comp (continuousOn_blow.comp_continuous
        (f := fun z : ℂ => ((1 : ℝ), (1 : ℝ), z)) (by fun_prop) fun _ => zero_lt_one' ℝ)))
  obtain ⟨a, ha, ha'⟩ := hG.exists_ratio (f' := fun z => T (blow 1 1 z)) (K' := sphere (0 : ℂ) 1)
    ⟨hG.1.mono sphere_subset_closedBall, fun z hz => hG.2 z (sphere_subset_closedBall hz)⟩
    hq.surjective (g := fun _ => 1) continuousOn_const (fun _ _ => by simp) fun z hz => by
      rw [blow_eq_infty hz, blow_eq_infty (by simp)]
  obtain ⟨n, hn⟩ := exists_hasWinding ha fun z hz => (ha' z (mem_sphere_zero_iff_norm.2 hz)).1
  exact ⟨n, G, hG, a, fun z hz => (ha' z hz).2, hn⟩

/-- **Homotopic spheres turn equally often**, whatever way the base point goes. -/
theorem HasSphereTurns.of_homotopic (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {T T' : C(OnePoint ℂ, X)} (h : T.Homotopic T') (hn : HasSphereTurns q w T n) :
    HasSphereTurns q w T' n := by
  obtain ⟨H⟩ := h
  let K := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1
  let F (a : ℝ × ℂ) : X := H (projIcc 0 1 zero_le_one a.1, blow 1 1 a.2)
  have hF : Continuous F := H.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk (continuousOn_blow.comp_continuous
      (f := fun a : ℝ × ℂ => ((1 : ℝ), (1 : ℝ), a.2)) (by fun_prop) fun _ => zero_lt_one' ℝ))
  obtain ⟨G, hG⟩ : ∃ G, IsSectionOver q w F K G := exists_lift w hq hfib
    (isCompact_Icc.prod (isCompact_closedBall 0 1)) (fun a ha t ht =>
      ((convex_Icc (0 : ℝ) 1).prod (convex_closedBall (0 : ℂ) 1)).smul_mem_of_zero_mem
        (Set.mk_mem_prod (left_mem_Icc.2 zero_le_one) (mem_closedBall_self zero_le_one)) ha ht)
    hF.continuousOn
  have hsub : Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1 ⊆ K := prod_mono_right sphere_subset_closedBall
  obtain ⟨a, ha, ha'⟩ := hG.exists_ratio (f' := F) (K' := Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1)
    ⟨hG.1.mono hsub, fun z hz => hG.2 z (hsub hz)⟩ hq.surjective (g := fun a => (a.1, 1))
    (by fun_prop) (fun a ha => ⟨ha.1, by simp⟩) fun a ha => by
      simp only [F]
      rw [blow_eq_infty ha.2, blow_eq_infty (by simp)]
  have key {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {k : ℤ} (hk : HasWinding (fun z => a (s, z)) k) :
      HasSphereTurns q w (fun z => H (⟨s, hs⟩, z)) k :=
    ⟨fun z => G (s, z), ⟨hG.1.comp (by fun_prop) fun z hz => ⟨hs, hz⟩, fun z hz p hp =>
      hG.2 (s, z) ⟨hs, hz⟩ p (hp.trans (by simp [F, projIcc_of_mem _ hs]))⟩,
      fun z => a (s, z), fun z hz => (ha' (s, z) ⟨hs, hz⟩).2, hk⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hne (s) (hs : s ∈ Icc (0 : ℝ) 1) (z : ℂ) (hz : ‖z‖ = 1) : a (s, z) ≠ 0 :=
    (ha' (s, z) ⟨hs, mem_sphere_zero_iff_norm.2 hz⟩).1
  obtain ⟨k, hk⟩ := exists_hasWinding (g := fun z => a (0, z))
    (ha.comp (by fun_prop) fun z hz => ⟨h0, hz⟩) (hne 0 h0)
  have h1 := key h0 hk
  have h2 := key (right_mem_Icc.2 zero_le_one)
    (MultiplicityUnique.hasWinding_of_homotopy (F := fun s z => a (s, z)) ha hne hk)
  have e0 : (fun z => H (⟨0, h0⟩, z)) = T := funext H.map_zero_left
  have e1 : (fun z => H (⟨1, right_mem_Icc.2 zero_le_one⟩, z)) = T' := funext H.map_one_left
  rw [e0] at h1
  rw [e1] at h2
  exact hn.unique hq.surjective h1 ▸ h2

/-- **Attaching a sphere** adds its turns to those of the disc. -/
theorem HasDiscWinding.attachToDisc (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ) {f : ℂ → X}
    (hf : ContinuousOn f (closedBall 0 1)) {T : C(OnePoint ℂ, X)} (hρ : 0 < ρ)
    (hc : ‖c‖ + ρ < 1) (hT : T ∞ = f c) (hn : HasDiscWinding q w f n)
    (hm : HasSphereTurns q w T m) : HasDiscWinding q w (attachToDisc f T c ρ) (n + m) := by
  obtain ⟨G₀, hG₀, hG₀', hn⟩ := hn
  obtain ⟨G, hG⟩ : ∃ G, IsSectionOver q w (FloerAnalysis.attachToDisc f T c ρ) (closedBall 0 1) G :=
    exists_lift w hq hfib (isCompact_closedBall (0 : ℂ) 1) (fun z hz t ht =>
      (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem (mem_closedBall_self zero_le_one) hz ht)
      (continuousOn_attachToDisc hf hρ hc hT)
  obtain ⟨a, ha, ha'⟩ := IsSectionOver.exists_ratio_attachToDisc hq.surjective hρ hc ⟨hG₀, hG₀'⟩ hG
  obtain ⟨k, hk, hk'⟩ := exists_hasWinding_ringAbout hρ hc ha fun z hz => (ha' z hz).1
  have hin {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : c + (ρ / 2) • z ∈ ringAbout c ρ := by
    simpa using segment_mem_ringAbout hρ hc (left_mem_Icc.2 zero_le_one)
      (mem_sphere_zero_iff_norm.1 hz)
  have hk2 : HasSphereTurns q w T k := hG.hasSphereTurns_of_attachToDisc (v := G₀ c) hρ hc hT
    (fun z hz => ⟨(ha' _ (hin hz)).1, by
      have h1 : ‖(ρ / 2) • z‖ = ρ / 2 := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hz, mul_one, Real.norm_of_nonneg (by linarith)]
      have h2 : ρ / (ρ / 2) = 2 := by field_simp
      have h3 : squeezeAbout c ρ (c + (ρ / 2) • z) = c := by
        rw [squeezeAbout, add_sub_cancel_left, h1, h2]
        simp
      rw [(ha' _ (hin hz)).2, h3]⟩) hk
  obtain rfl := hm.unique hq.surjective hk2
  refine ⟨G, hG.1, hG.2, ?_⟩
  rw [add_comm n m]
  refine (hk'.mul hn).congr fun z hz => ?_
  have hz' : ρ ≤ ‖z - c‖ := by linarith [norm_sub_norm_le z c]
  have h4 := (ha' z ⟨mem_closedBall_zero_iff.2 hz.le, by simpa using (by linarith)⟩).2
  rw [h4, squeezeAbout_of_le hz']
  rfl

end FloerAnalysis
