/-
Two Riemann surfaces joined by a neck, and the complex structure as the joined path.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.RiemannSurface.InverseHolomorphic

/-!
# Plumbing of two Riemann surfaces

For charts `z` of `S` and `w` of `T` whose targets contain the closed unit disc and `0 < ε < 1`,
the complements of the discs of radius `ε` are glued along the annuli `ε < ‖z‖ < 1` and
`ε < ‖w‖ < 1` by `z w = ε`.  The result is a Riemann surface with a plumbing.

## Main results

* `FloerAnalysis.exists_neckSum`: connected sums exist for every neck parameter.
* `FloerAnalysis.mem_source_of_notMem_disc`: points off the discs of radius `√ε` are in the parts.
* `FloerAnalysis.mfderiv_mk_joined_I`: the map of a product of distinct points of the one summand
  and a point of the other into the symmetric product of the sum commutes with `i`.
-/

noncomputable section

open Set Metric Function Filter Topology HeegaardFloer TopologicalSpace
open scoped Manifold ContDiff

namespace FloerAnalysis

namespace PlumbingModel

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ} {ε : ℝ}

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A closed disc of a chart is compact. -/
theorem isCompact_disc (hz : closedBall (0 : ℂ) 1 ⊆ z.target) {r : ℝ} (hr : r ≤ 1) :
    IsCompact (z.symm '' closedBall 0 r) :=
  (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
    (z.continuousOn_symm.mono ((closedBall_subset_closedBall hr).trans hz))

/-- The complement of the closed disc of radius `ε`. -/
def piece (z : OpenPartialHomeomorph S ℂ) (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hε : ε < 1) :
    Opens S :=
  ⟨(z.symm '' closedBall 0 ε)ᶜ, (isCompact_disc hz hε.le).isClosed.isOpen_compl⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A point of the closed disc has its coordinate in the disc. -/
theorem norm_le_of_mem_disc (hz : closedBall (0 : ℂ) 1 ⊆ z.target) {r : ℝ} (hr : r ≤ 1) {x : S}
    (hx : x ∈ z.symm '' closedBall 0 r) : x ∈ z.source ∧ ‖z x‖ ≤ r := by
  obtain ⟨a, ha, rfl⟩ := hx
  have hat := hz (closedBall_subset_closedBall hr ha)
  rw [z.right_inv hat]
  exact ⟨z.map_target hat, mem_closedBall_zero_iff.1 ha⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A point of the chart of coordinate at most `r` is in the closed disc. -/
theorem mem_disc {r : ℝ} {x : S} (hx : x ∈ z.source) (h : ‖z x‖ ≤ r) :
    x ∈ z.symm '' closedBall 0 r :=
  ⟨z x, mem_closedBall_zero_iff.2 h, z.left_inv hx⟩

/-- Off the disc of radius `ε` the coordinate is longer than `ε`. -/
theorem lt_norm (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hε : ε < 1) (x : piece z hz hε)
    (hx : (x : S) ∈ z.source) : ε < ‖z x‖ :=
  not_le.1 fun h => x.2 (mem_disc hx h)

/-- The collar `ε < ‖z‖ < 1` in the complement of the disc. -/
def collar (z : OpenPartialHomeomorph S ℂ) (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hε : ε < 1) :
    Opens (piece z hz hε) :=
  ⟨Subtype.val ⁻¹' (z.source ∩ z ⁻¹' ball 0 1),
    (z.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val⟩

open Classical in
/-- The point with coordinate `ε / z x` on the other side of the neck, and some point off the
disc where there is none. -/
def cross (z : OpenPartialHomeomorph S ℂ) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (w : OpenPartialHomeomorph T ℂ) (hw : closedBall (0 : ℂ) 1 ⊆ w.target) (hε : ε < 1)
    (x : piece z hz hε) : piece w hw hε :=
  if h : w.symm ((ε : ℂ) / z x) ∈ piece w hw hε then ⟨_, h⟩
  else ⟨w.symm 1, fun h => by
    have h1 : (1 : ℂ) ∈ closedBall 0 1 := by simp
    have := (norm_le_of_mem_disc hw hε.le h).2
    rw [w.right_inv (hw h1), norm_one] at this
    linarith⟩

variable (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hw : closedBall (0 : ℂ) 1 ⊆ w.target)
  (hε₀ : 0 < ε) (hε : ε < 1)

/-- In the collar `ε / z` lies between `ε` and `1`. -/
theorem norm_div_mem (hε₀ : 0 < ε) (x : piece z hz hε) (hx : x ∈ collar z hz hε) :
    ‖(ε : ℂ) / z x‖ ∈ Ioo ε 1 := by
  obtain ⟨hs, hb⟩ := hx
  have h1 : ‖z x‖ < 1 := mem_ball_zero_iff.1 hb
  have h2 := lt_norm hz hε x hs
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε₀.le]
  constructor
  · rw [lt_div_iff₀ (hε₀.trans h2)]
    nlinarith
  · rw [div_lt_one (hε₀.trans h2)]
    exact h2

omit [ChartedSpace ℂ T] [RiemannSurface T] in
/-- The coordinate `ε / z` is a value of the chart. -/
theorem div_mem_target (hw : closedBall (0 : ℂ) 1 ⊆ w.target) (hε₀ : 0 < ε) (x : piece z hz hε)
    (hx : x ∈ collar z hz hε) : (ε : ℂ) / z x ∈ w.target :=
  hw (mem_closedBall_zero_iff.2 (norm_div_mem hz hε hε₀ x hx).2.le)

/-- The crossed point of a point of the collar. -/
theorem coe_cross (hε₀ : 0 < ε) (x : piece z hz hε) (hx : x ∈ collar z hz hε) :
    (cross z hz w hw hε x : T) = w.symm ((ε : ℂ) / z x) := by
  have h : w.symm ((ε : ℂ) / z x) ∈ piece w hw hε := fun h => by
    have := (norm_le_of_mem_disc hw hε.le h).2
    rw [w.right_inv (div_mem_target hz hε hw hε₀ x hx)] at this
    linarith [(norm_div_mem hz hε hε₀ x hx).1]
  rw [cross, dif_pos h]

/-- Crossing lands in the collar. -/
theorem cross_mem (hε₀ : 0 < ε) (x : piece z hz hε) (hx : x ∈ collar z hz hε) :
    cross z hz w hw hε x ∈ collar w hw hε := by
  show (cross z hz w hw hε x : T) ∈ w.source ∩ w ⁻¹' ball 0 1
  rw [coe_cross hz hw hε hε₀ x hx]
  refine ⟨w.map_target (div_mem_target hz hε hw hε₀ x hx), ?_⟩
  rw [mem_preimage, w.right_inv (div_mem_target hz hε hw hε₀ x hx), mem_ball_zero_iff]
  exact (norm_div_mem hz hε hε₀ x hx).2

/-- Crossing twice gives the point back. -/
theorem cross_cross (hε₀ : 0 < ε) (x : piece z hz hε) (hx : x ∈ collar z hz hε) :
    cross w hw z hz hε (cross z hz w hw hε x) = x := by
  refine Subtype.ext ?_
  have h0 : z x ≠ 0 := norm_pos_iff.1 (hε₀.trans (lt_norm hz hε x hx.1))
  rw [coe_cross hw hz hε hε₀ _ (cross_mem hz hw hε hε₀ x hx), coe_cross hz hw hε hε₀ x hx,
    w.right_inv (div_mem_target hz hε hw hε₀ x hx),
    div_div_cancel₀ (by exact_mod_cast hε₀.ne'), z.left_inv hx.1]

/-- Crossing is holomorphic on the collar. -/
theorem contMDiffAt_cross (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hwm : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) (hε₀ : 0 < ε) (x : piece z hz hε)
    (hx : x ∈ collar z hz hε) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (cross z hz w hw hε) x := by
  rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
  have h0 : z x ≠ 0 := norm_pos_iff.1 (hε₀.trans (lt_norm hz hε x hx.1))
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun x : piece z hz hε => z (x : S)) x :=
    ((contMDiffOn_of_mem_maximalAtlas hzm).contMDiffAt (z.open_source.mem_nhds hx.1)).comp x
      contMDiff_subtype_val.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun u : ℂ => (ε : ℂ) / u) (z x) :=
    (contDiffAt_const.div contDiffAt_id h0).contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω w.symm ((ε : ℂ) / z x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hwm).contMDiffAt
      (w.open_target.mem_nhds (div_mem_target hz hε hw hε₀ x hx))
  refine (h3.comp x (h2.comp x h1)).congr_of_eventuallyEq ?_
  filter_upwards [(collar z hz hε).isOpen.mem_nhds hx] with x' hx'
  exact coe_cross hz hw hε hε₀ x' hx'

/-- The gluing data of the neck. -/
def gluing (hε₀ : 0 < ε) (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hwm : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) :
    Manifold.OpenGluing (piece z hz hε) (piece w hw hε) where
  U := collar z hz hε
  V := collar w hw hε
  σ := cross z hz w hw hε
  τ := cross w hw z hz hε
  σ_mem := cross_mem hz hw hε hε₀
  τ_mem := cross_mem hw hz hε hε₀
  τ_σ := cross_cross hz hw hε hε₀
  σ_τ := cross_cross hw hz hε hε₀
  continuousOn_σ x hx :=
    (contMDiffAt_cross hz hw hε hzm hwm hε₀ x hx).continuousAt.continuousWithinAt
  continuousOn_τ x hx :=
    (contMDiffAt_cross hw hz hε hwm hzm hε₀ x hx).continuousAt.continuousWithinAt

variable (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hwm : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T)

/-- The connected sum. -/
abbrev Sum : Type := (gluing hz hw hε hε₀ hzm hwm).Space

/-- The identifications of the neck are holomorphic. -/
theorem hasTransitions :
    Manifold.HasContMDiffTransitions 𝓘(ℂ) ω (gluing hz hw hε hε₀ hzm hwm).proj := by
  set G := gluing hz hw hε hε₀ hzm hwm with hG
  refine Manifold.hasContMDiffTransitions_sumElim
    (Manifold.hasContMDiffTransitions_of_injective G.inl_injective)
    (Manifold.hasContMDiffTransitions_of_injective G.inr_injective) ?_ ?_
  · intro a b hab
    obtain ⟨ha, rfl⟩ := G.inl_eq_inr_iff.1 hab
    exact ⟨G.σ, contMDiffAt_cross hz hw hε hzm hwm hε₀ a ha, rfl, G.inr_σ_eventuallyEq ha⟩
  · intro b a hab
    obtain ⟨ha, rfl⟩ := G.inl_eq_inr_iff.1 hab.symm
    exact ⟨G.τ, contMDiffAt_cross hw hz hε hwm hzm hε₀ _ (G.σ_mem a ha), G.τ_σ a ha,
      G.inl_τ_eventuallyEq (G.σ_mem a ha)⟩

/-- The connected sum is Hausdorff. -/
theorem t2Space : T2Space (Sum hz hw hε₀ hε hzm hwm) := by
  have hs : Real.sqrt ε < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  refine (gluing hz hw hε hε₀ hzm hwm).t2Space fun x y hx hy => ?_
  refine ⟨Subtype.val ⁻¹' (z.symm '' closedBall 0 (Real.sqrt ε))ᶜ,
    Subtype.val ⁻¹' (w.symm '' closedBall 0 (Real.sqrt ε))ᶜ,
    (isCompact_disc hz hs.le).isClosed.isOpen_compl.preimage continuous_subtype_val,
    (isCompact_disc hw hs.le).isClosed.isOpen_compl.preimage continuous_subtype_val,
    fun h => hx ⟨(norm_le_of_mem_disc hz hs.le h).1,
      mem_ball_zero_iff.2 ((norm_le_of_mem_disc hz hs.le h).2.trans_lt hs)⟩,
    fun h => hy ⟨(norm_le_of_mem_disc hw hs.le h).1,
      mem_ball_zero_iff.2 ((norm_le_of_mem_disc hw hs.le h).2.trans_lt hs)⟩, ?_⟩
  intro x' hx' hxU hy'
  have hsrc : (x' : S) ∈ z.source := hxU.1
  have h1 : Real.sqrt ε < ‖z x'‖ := not_le.1 fun h => hx' (mem_disc hsrc h)
  refine hy' ?_
  show (cross z hz w hw hε x' : T) ∈ _
  rw [coe_cross hz hw hε hε₀ x' hxU]
  refine ⟨(ε : ℂ) / z x', mem_closedBall_zero_iff.2 ?_, rfl⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε₀.le,
    div_le_iff₀ ((Real.sqrt_nonneg ε).trans_lt h1)]
  nlinarith [Real.mul_self_sqrt hε₀.le, Real.sqrt_nonneg ε]

/-- The connected sum is a Riemann surface. -/
theorem riemannSurface : RiemannSurface (Sum hz hw hε₀ hε hzm hwm) :=
  { toIsManifold := Manifold.isManifold_chartedSpace
      (gluing hz hw hε hε₀ hzm hwm).isLocalHomeomorph_proj
      (gluing hz hw hε hε₀ hzm hwm).surjective_proj (hasTransitions hz hw hε₀ hε hzm hwm)
    toT2Space := t2Space hz hw hε₀ hε hzm hwm }

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- An open embedding of an open piece as an open partial homeomorphism of the whole. -/
theorem exists_extend {A : Type} [TopologicalSpace A] (U : Opens S) (f : U → A)
    (hf : IsOpenEmbedding f) (hU : Nonempty U) :
    ∃ e : OpenPartialHomeomorph S A, e.source = U ∧ e.target = range f ∧
      ∀ x : U, e x = f x := by
  have : Nonempty U := hU
  refine ⟨(U.openPartialHomeomorphSubtypeCoe hU).symm ≫ₕ hf.toOpenPartialHomeomorph f, ?_, ?_,
    fun x => ?_⟩
  · simp
  · simp
  · show f ((U.openPartialHomeomorphSubtypeCoe hU).symm ((U.openPartialHomeomorphSubtypeCoe hU) x))
      = f x
    rw [(U.openPartialHomeomorphSubtypeCoe hU).left_inv (by simp)]

end PlumbingModel

open PlumbingModel in
/-- **Connected sums exist**: any two Riemann surfaces with discs are glued by `z w = ε` to a
Riemann surface, for every `ε` between `0` and `1`. -/
theorem exists_neckSum {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {z : OpenPartialHomeomorph S ℂ}
    {w : OpenPartialHomeomorph T ℂ} (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hwm : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hw : closedBall (0 : ℂ) 1 ⊆ w.target) {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace ℂ A) (_ : RiemannSurface A)
      (_ : Nonempty A) (e₁ : OpenPartialHomeomorph S A) (e₂ : OpenPartialHomeomorph T A),
      e₁.source = (z.symm '' closedBall 0 ε)ᶜ ∧ e₂.source = (w.symm '' closedBall 0 ε)ᶜ ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₁ e₁.source ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₂ e₂.source ∧
        e₁.target ∪ e₂.target = univ ∧
        ∀ x ∈ e₁.source, ∀ y ∈ e₂.source, e₁ x = e₂ y ↔
          x ∈ z.source ∧ y ∈ w.source ∧ ‖z x‖ < 1 ∧ z x * w y = (ε : ℂ) := by
  set G := gluing hz hw hε hε₀ hzm hwm with hG
  have := riemannSurface hz hw hε₀ hε hzm hwm
  have hne : ∀ {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R]
      {c : OpenPartialHomeomorph R ℂ} (hc : closedBall (0 : ℂ) 1 ⊆ c.target),
      Nonempty (piece c hc hε) := fun {R} _ _ _ {c} hc => ⟨⟨c.symm 1, fun h => by
    have := (norm_le_of_mem_disc hc hε.le h).2
    rw [c.right_inv (hc (by simp)), norm_one] at this
    linarith⟩⟩
  obtain ⟨e₁, hs₁, ht₁, he₁⟩ :=
    exists_extend (piece z hz hε) G.inl G.isOpenEmbedding_inl (hne hz)
  obtain ⟨e₂, hs₂, ht₂, he₂⟩ :=
    exists_extend (piece w hw hε) G.inr G.isOpenEmbedding_inr (hne hw)
  have hloc : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω G.proj :=
    Manifold.isLocalDiffeomorph_chartedSpace G.isLocalHomeomorph_proj G.surjective_proj
      (hasTransitions hz hw hε₀ hε hzm hwm)
  refine ⟨G.Space, inferInstance, inferInstance, this, (hne hz).map G.inl, e₁, e₂, hs₁, hs₂, ?_,
    ?_, ?_, ?_⟩
  · intro x hx
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    rw [hs₁] at hx
    obtain ⟨x, rfl⟩ : ∃ x' : piece z hz hε, (x' : S) = x := ⟨⟨x, hx⟩, rfl⟩
    refine ContMDiffAt.mdifferentiableAt (n := ω) ?_ (by simp)
    rw [← contMDiffAt_subtype_iff]
    exact ((hloc.contMDiff.comp ContMDiff.inl).contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall he₁)
  · intro y hy
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    rw [hs₂] at hy
    obtain ⟨y, rfl⟩ : ∃ y' : piece w hw hε, (y' : T) = y := ⟨⟨y, hy⟩, rfl⟩
    refine ContMDiffAt.mdifferentiableAt (n := ω) ?_ (by simp)
    rw [← contMDiffAt_subtype_iff]
    exact ((hloc.contMDiff.comp ContMDiff.inr).contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall he₂)
  · rw [ht₁, ht₂, eq_univ_iff_forall]
    intro q
    obtain ⟨a | b, rfl⟩ := G.surjective_proj q
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  · intro x hx y hy
    rw [hs₁] at hx
    obtain ⟨x, rfl⟩ : ∃ x' : piece z hz hε, (x' : S) = x := ⟨⟨x, hx⟩, rfl⟩
    rw [hs₂] at hy
    obtain ⟨y, rfl⟩ : ∃ y' : piece w hw hε, (y' : T) = y := ⟨⟨y, hy⟩, rfl⟩
    rw [he₁, he₂, G.inl_eq_inr_iff]
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε₀.ne'
    constructor
    · rintro ⟨hxU, hxy⟩
      have hmem := cross_mem hz hw hε hε₀ x hxU
      change cross z hz w hw hε x = y at hxy
      rw [hxy] at hmem
      refine ⟨hxU.1, hmem.1, mem_ball_zero_iff.1 hxU.2, ?_⟩
      rw [← hxy, coe_cross hz hw hε hε₀ x hxU, w.right_inv (div_mem_target hz hε hw hε₀ x hxU),
        mul_div_cancel₀ _ (norm_pos_iff.1 (hε₀.trans (lt_norm hz hε x hxU.1)))]
    · rintro ⟨hxs, hys, hn, hp⟩
      have hxU : x ∈ collar z hz hε := ⟨hxs, mem_ball_zero_iff.2 hn⟩
      refine ⟨hxU, Subtype.ext ?_⟩
      show (cross z hz w hw hε x : T) = y
      rw [coe_cross hz hw hε hε₀ x hxU, ← hp, mul_div_cancel_left₀ _
        (norm_pos_iff.1 (hε₀.trans (lt_norm hz hε x hxs))), w.left_inv hys]

/-- A point off the disc of radius `√ε`, `0 < ε < 1`, is off that of radius `ε`. -/
theorem mem_source_of_notMem_disc {S A : Type*} [TopologicalSpace S] [TopologicalSpace A]
    {z : OpenPartialHomeomorph S ℂ} {ε : ℝ} {e : OpenPartialHomeomorph S A}
    (h : e.source = (z.symm '' closedBall 0 ε)ᶜ) (hε₀ : 0 < ε) (hε : ε < 1) {x : S}
    (hx : x ∉ z.symm '' closedBall 0 (Real.sqrt ε)) : x ∈ e.source :=
  h ▸ fun hd => hx (image_mono
    (closedBall_subset_closedBall (Real.le_sqrt_of_sq_le (by nlinarith))) hd)

/-- The map of a product of distinct points of the one summand and a point of the other into the
symmetric product of the sum commutes with `i`. -/
theorem mfderiv_mk_joined_I {S T A : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
    [TopologicalSpace A] [ChartedSpace ℂ A] [RiemannSurface A] [Nonempty A] {d d' : ℕ}
    {e₁ : OpenPartialHomeomorph S A} {e₂ : OpenPartialHomeomorph T A}
    (he₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₁ e₁.source)
    (he₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₂ e₂.source) (σ : Fin d' → Option (Fin d))
    {p : Fin d → S} (hinj : Injective p) (hp : ∀ k, p k ∈ e₁.source) {y : T} (hy : y ∈ e₂.source)
    {v v₂ : Fin d → ℂ} (u : ℂ)
    (hv : mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
        SymmetricProductSpace.mk p v₂ =
      complexStructure (SymmetricProductSpace S d) (SymmetricProductSpace.mk p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk p v)) :
    mfderiv ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d' → ℂ)
        (fun a : (Fin d → S) × T =>
          SymmetricProductSpace.mk fun i => (σ i).elim (e₂ a.2) fun k => e₁ (a.1 k))
        (p, y) (v₂, Complex.I * u) =
      complexStructure (SymmetricProductSpace A d')
        (SymmetricProductSpace.mk fun i => (σ i).elim (e₂ y) fun k => e₁ (p k))
        (mfderiv ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d' → ℂ)
          (fun a : (Fin d → S) × T =>
            SymmetricProductSpace.mk fun i => (σ i).elim (e₂ a.2) fun k => e₁ (a.1 k))
          (p, y) (v, u)) := by
  -- the hypothesis says `v₂ = i v`
  have hv₂ : v₂ = Complex.I • v := by
    refine (SymmetricProductSpace.bijective_mfderiv_mk hinj).1 ?_
    set D : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p with hD
    change D v₂ = D (Complex.I • v)
    rw [map_smul]
    refine ((ComplexStructurePath.mfderiv_mk_real p v₂).symm.trans hv).trans ?_
    exact congrArg (fun q : Fin d → ℂ => Complex.I • q) (ComplexStructurePath.mfderiv_mk_real p v)
  -- the map of the product into the symmetric product is holomorphic
  have hF : MDifferentiableAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)).prod 𝓘(ℂ))
      𝓘(ℂ, Fin d' → ℂ) (fun a : (Fin d → S) × T =>
        SymmetricProductSpace.mk fun i => (σ i).elim (e₂ a.2) fun k => e₁ (a.1 k)) (p, y) := by
    refine (SymmetricProductSpace.mdifferentiable_mk _).comp _ ?_
    have hproj : ∀ k, MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ)
        (fun f : Fin d → S => f k) p := fun k =>
      ((Manifold.contMDiff_pi_apply (n := ω) (fun _ : Fin d => 𝓘(ℂ))
        (M := fun _ : Fin d => S) k) p).mdifferentiableAt (by simp)
    have hcoord : ∀ i, MDifferentiableAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)).prod 𝓘(ℂ))
        𝓘(ℂ) (fun a : (Fin d → S) × T => (σ i).elim (e₂ a.2) fun k => e₁ (a.1 k)) (p, y) := by
      intro i
      cases σ i with
      | none =>
        exact ((he₂ y hy).mdifferentiableAt
          (e₂.open_source.mem_nhds hy)).comp_of_eq (p, y) mdifferentiableAt_snd rfl
      | some k =>
        exact ((he₁ (p k) (hp k)).mdifferentiableAt
          (e₁.open_source.mem_nhds (hp k))).comp_of_eq (p, y)
            ((hproj k).comp_of_eq (p, y) mdifferentiableAt_fst rfl) rfl
    rw [mdifferentiableAt_iff]
    refine ⟨continuousAt_pi.2 fun i => (hcoord i).continuousAt, ?_⟩
    exact differentiableWithinAt_pi.2 fun i => (hcoord i).differentiableWithinAt_writtenInExtChartAt
  -- its real derivative is the complex one
  set F := fun a : (Fin d → S) × T =>
    SymmetricProductSpace.mk fun i => (σ i).elim (e₂ a.2) fun k => e₁ (a.1 k)
  set L : ((Fin d → ℂ) × ℂ) →L[ℂ] (Fin d' → ℂ) :=
    mfderiv ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin d' → ℂ) F (p, y)
  have hr : HasMFDerivAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin d' → ℂ) F (p, y) (L.restrictScalars ℝ) := by
    have h2 : HasFDerivWithinAt
        (writtenInExtChartAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)).prod 𝓘(ℂ))
          𝓘(ℂ, Fin d' → ℂ) (p, y) F) L
        (range ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)).prod 𝓘(ℂ)))
        (extChartAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)).prod 𝓘(ℂ)) (p, y) (p, y)) :=
      hF.hasMFDerivAt.2
    exact ⟨hF.hasMFDerivAt.1, h2.restrictScalars ℝ⟩
  rw [hr.mfderiv, hv₂]
  show L (Complex.I • v, Complex.I * u) = Complex.I • L (v, u)
  rw [← map_smul]
  rfl

end FloerAnalysis

end
