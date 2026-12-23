/-
Round models: balls, and balls times a closed manifold, with their bands.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.DomainGluing
import Canon.Lemmas.Bordism.GluckCriterion.TubeCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Round models

A round model is an oriented manifold over `ℝⁿ` in which maps of `ℝⁿ` lift and whose part over
the unit sphere is a closed manifold `Y`.  The examples are `ℝⁿ`, with `Y` the sphere, and
`ℝ³ × S¹`, with `Y` the product of the sphere and the circle.  Both algebras of a four-dimensional
theory come from balls with balls removed in `ℝⁿ`, read in such a model.

## Main definitions

* `BordismB.HandleCalculus.RoundAlgebra.IsEmb o' f`: an embedding of `ℝⁿ` carrying its orientation
  to `o'`.
* `BordismB.HandleCalculus.RoundAlgebra.RoundModel n Y o`: a round model.
* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.boundary M γ`: the parametrisation by `Y` of the
  part over
  the image of the unit sphere under `γ`.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.band_pos`, `band_neg`: bands about these parts.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

/-- An injective local diffeomorphism of `ℝⁿ` which carries the standard orientation to `o'`. -/
def IsEmb {n : ℕ} (o' : Manifold.Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f ∧ Injective f ∧
    (Manifold.Orientation.euclidean n).Preserves o' f

/-- An oriented manifold over `ℝⁿ` in which maps of `ℝⁿ` lift, with a radial collar by `Y` of
the part over the unit sphere. -/
structure RoundModel {m : ℕ} (n : ℕ) (Y : ClosedOrientedManifold m) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] (o : Manifold.Orientation I X) where
  /-- The projection to `ℝⁿ`. -/
  proj : X → EuclideanSpace ℝ (Fin n)
  /-- The lift of a map of `ℝⁿ`. -/
  lift : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) → X → X
  /-- The radial collar. -/
  collar : ℝ × Y.carrier → X
  isRadialCollar : IsRadialCollar o (fun x => ‖proj x‖) collar
  continuous_proj : Continuous proj
  proj_lift : ∀ f x, proj (lift f x) = f (proj x)
  lift_congr : ∀ {f g x}, f (proj x) = g (proj x) → lift f x = lift g x
  lift_id : ∀ x, lift id x = x
  lift_comp : ∀ g f x, lift (g ∘ f) x = lift g (lift f x)
  isLocalDiffeomorphAt_lift : ∀ {f x}, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f (proj x) →
    IsLocalDiffeomorphAt I I ∞ (lift f) x
  preservesAt_lift : ∀ {f x}, MDifferentiableAt (𝓡 n) (𝓡 n) f (proj x) →
    (Manifold.Orientation.euclidean n).PreservesAt (Manifold.Orientation.euclidean n) f (proj x) →
    o.PreservesAt o (lift f) x
  preservesAt_neg_lift : ∀ {f x}, MDifferentiableAt (𝓡 n) (𝓡 n) f (proj x) →
    (Manifold.Orientation.euclidean n).PreservesAt (-Manifold.Orientation.euclidean n) f (proj x) →
    o.PreservesAt (-o) (lift f) x
  collar_scale : ∀ {s : ℝ} (y), 1 / 2 < s → s < 3 / 2 →
    lift (fun v => s • v) (collar (0, y)) = collar (s - 1, y)

variable {m n : ℕ} {Y : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}

namespace RoundModel

variable (M : RoundModel n Y o)

/-- The parametrisation by `Y` of the part over the image of the unit sphere under `γ`. -/
def boundary (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (y : Y.carrier) : X :=
  M.lift γ (M.collar (0, y))

/-- The radius of the collar. -/
theorem norm_proj_collar {p : ℝ × Y.carrier} (hp : |p.1| < 1 / 2) :
    ‖M.proj (M.collar p)‖ = 1 + p.1 :=
  M.isRadialCollar.eq p hp

/-- The middle of the collar lies over the unit sphere. -/
theorem norm_proj_collar_zero (y : Y.carrier) : ‖M.proj (M.collar (0, y))‖ = 1 :=
  (M.norm_proj_collar (p := (0, y)) (by norm_num)).trans (add_zero 1)

/-- The collar at a height is the lift of a dilation of its middle. -/
theorem collar_eq_boundary {t : ℝ} (y : Y.carrier) (ht : |t| < 1 / 2) :
    M.collar (t, y) = M.boundary (fun v => (1 + t) • v) y := by
  rw [boundary, M.collar_scale y (by linarith [(abs_lt.1 ht).1]) (by linarith [(abs_lt.1 ht).2]),
    add_sub_cancel_left]

/-- The parametrisation depends only on the values on the unit sphere. -/
theorem boundary_congr {γ γ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : ∀ v, ‖v‖ = 1 → γ v = γ' v) : M.boundary γ = M.boundary γ' :=
  funext fun y => M.lift_congr (h _ (M.norm_proj_collar_zero y))

/-- The parametrisation of a composite. -/
theorem lift_boundary (f γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Y.carrier) : M.lift f (M.boundary γ y) = M.boundary (f ∘ γ) y :=
  (M.lift_comp f γ _).symm

/-- The part over the image of a set is the lift of the part over the set. -/
theorem image_lift_preimage {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U S : Set (EuclideanSpace ℝ (Fin n))} (hfi : InjOn f U) (hS : S ⊆ U) :
    M.lift f '' (M.proj ⁻¹' S) = M.proj ⁻¹' (f '' S) := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨M.proj x, hx, (M.proj_lift f x).symm⟩
  · obtain ⟨v, hv, hvx⟩ := hx
    have hmem : ∃ a ∈ U, f a = M.proj x := ⟨v, hS hv, hvx⟩
    have hg : invFunOn f U (M.proj x) = v :=
      hfi (invFunOn_mem hmem) (hS hv) ((invFunOn_eq hmem).trans hvx.symm)
    refine ⟨M.lift (invFunOn f U) x, ?_, ?_⟩
    · show M.proj _ ∈ S
      rwa [M.proj_lift, hg]
    · rw [← M.lift_comp]
      exact (M.lift_congr (show (f ∘ invFunOn f U) (M.proj x) = id (M.proj x) from
        invFunOn_eq hmem)).trans (M.lift_id x)

/-- The lift of a map is one-to-one over a set where the map is. -/
theorem injOn_lift {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hfi : InjOn f U) :
    InjOn (M.lift f) (M.proj ⁻¹' U) := by
  intro x hx x' hx' e
  have hp : M.proj x = M.proj x' :=
    hfi hx hx' (by rw [← M.proj_lift f x, ← M.proj_lift f x', e])
  have hl : ∀ z, M.proj z ∈ U → M.lift (invFunOn f U) (M.lift f z) = z := fun z hz => by
    rw [← M.lift_comp]
    exact (M.lift_congr (show (invFunOn f U ∘ f) (M.proj z) = id (M.proj z) from
      hfi.leftInvOn_invFunOn hz)).trans (M.lift_id z)
  rw [← hl x hx, e, hl x' hx']

/-- The parts over the unit sphere and its collar. -/
theorem range_collar_eq (S : Set ℝ) (hS : ∀ t ∈ S, |t| < 1 / 2) :
    M.collar '' (S ×ˢ univ) = M.proj ⁻¹' {v | ‖v‖ - 1 ∈ S} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩
    show ‖M.proj (M.collar (t, y))‖ - 1 ∈ S
    rwa [M.norm_proj_collar (p := (t, y)) (hS t ht), add_sub_cancel_left]
  · obtain ⟨p, hp, rfl⟩ := M.isRadialCollar.cover x (hS _ hx)
    refine ⟨p, ⟨?_, mem_univ _⟩, rfl⟩
    have hx' : ‖M.proj (M.collar p)‖ - 1 ∈ S := hx
    rwa [M.norm_proj_collar hp, add_sub_cancel_left] at hx'

/-- The image of a parametrisation. -/
theorem range_boundary {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hγ : Injective γ) : range (M.boundary γ) = M.proj ⁻¹' (γ '' Metric.sphere 0 1) := by
  rw [← M.image_lift_preimage hγ.injOn (subset_univ _),
    show (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = {v | ‖v‖ - 1 ∈ ({0} : Set ℝ)} from
      Set.ext fun v => by simp [sub_eq_zero],
    ← M.range_collar_eq {0} (by norm_num), image_image]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(0, y), ⟨rfl, mem_univ _⟩, rfl⟩
  · rintro ⟨⟨t, y⟩, ⟨rfl, -⟩, rfl⟩
    exact ⟨y, rfl⟩

/-- The part over an embedded shell, read from the collar. -/
theorem image_band_eq {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hγ : Injective γ) {τ : ℝ → ℝ} {S : Set ℝ} (hS : ∀ t ∈ S, |τ t| < 1 / 2) :
    (fun p : ℝ × Y.carrier => M.lift γ (M.collar (τ p.1, p.2))) '' (S ×ˢ univ) =
      M.proj ⁻¹' (γ '' {v | ‖v‖ - 1 ∈ τ '' S}) := by
  rw [← M.image_lift_preimage hγ.injOn (subset_univ _),
    ← M.range_collar_eq (τ '' S) (fun t ⟨s, hs, e⟩ => e ▸ hS s hs), image_image]
  ext x
  constructor
  · rintro ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩
    exact ⟨(τ t, y), ⟨⟨t, ht, rfl⟩, mem_univ _⟩, rfl⟩
  · rintro ⟨⟨_, y⟩, ⟨⟨t, ht, rfl⟩, -⟩, rfl⟩
    exact ⟨(t, y), ⟨ht, mem_univ _⟩, rfl⟩

/-- Where a band lies. -/
theorem proj_band (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (y : Y.carrier) (ht : |t| < 1 / 2) :
    ∃ v, ‖v‖ = 1 + t ∧ M.proj (M.lift γ (M.collar (t, y))) = γ v :=
  ⟨_, M.norm_proj_collar (p := (t, y)) ht, M.proj_lift _ _⟩

/-- A change of height with positive derivative. -/
theorem lineMap_spec {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) {t τ' : ℝ} (hd : HasDerivAt τ τ' t)
    (hne : τ' ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ τ t := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hτ.contMDiff.contMDiffAt) ?_
  rw [Manifold.mfderiv_eq_smul_id_of_hasDerivAt hd]
  exact (LinearEquiv.smulOfNeZero ℝ ℝ τ' hne).bijective

/-- The band of a change of height is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_band
    {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hγ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ γ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {p : ℝ × Y.carrier} {τ' : ℝ} (hd : HasDerivAt τ τ' p.1) (hne : τ' ≠ 0)
    (hp : |τ p.1| < 1 / 2) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞
      (fun q : ℝ × Y.carrier => M.lift γ (M.collar (τ q.1, q.2))) p := by
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map τ (id : Y.carrier → Y.carrier)) p := IsLocalDiffeomorphAt.prodMap
    (lineMap_spec hτ hd hne) ((Diffeomorph.refl (𝓡 m) _ ∞).isLocalDiffeomorph p.2)
  exact IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _ h1 (M.isRadialCollar.smooth (τ p.1, p.2) hp))
    (M.isLocalDiffeomorphAt_lift (hγ _))

/-- A band about a positive embedding, of increasing height, preserves orientation. -/
theorem preservesAt_band_pos {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hγ : IsEmb (Manifold.Orientation.euclidean n) γ)
    {τ : ℝ → ℝ} {p : ℝ × Y.carrier} {τ' : ℝ} (hd : HasDerivAt τ τ' p.1) (hpos : 0 < τ')
    (hp : |τ p.1| < 1 / 2) :
    (Manifold.lineOrientation.prod Y.orientation).PreservesAt o
      (fun q : ℝ × Y.carrier => M.lift γ (M.collar (τ q.1, q.2))) p := by
  have hs := M.isRadialCollar.smooth (τ p.1, p.2) hp
  refine Manifold.Orientation.PreservesAt.comp (g := M.lift γ)
    (f := fun q : ℝ × Y.carrier => M.collar (τ q.1, q.2))
    (M.preservesAt_lift ((hγ.1 _).mdifferentiableAt (by simp)) (hγ.2.2 _))
    (Manifold.Orientation.PreservesAt.comp (g := M.collar) (f := Prod.map τ id)
      (M.isRadialCollar.preserves (τ p.1, p.2) hp)
      (Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd hpos _)
        (Y.orientation.preservesAt_id p.2) hd.differentiableAt.mdifferentiableAt
        mdifferentiableAt_id)
      (hs.mdifferentiableAt (by simp))
      (hd.differentiableAt.mdifferentiableAt.prodMap mdifferentiableAt_id))
    ((M.isLocalDiffeomorphAt_lift (hγ.1 _)).mdifferentiableAt (by simp))
    ((hs.mdifferentiableAt (by simp)).comp p
      (hd.differentiableAt.mdifferentiableAt.prodMap mdifferentiableAt_id))

/-- A band about a negative embedding, of decreasing height, preserves orientation. -/
theorem preservesAt_band_neg {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hγ : IsEmb (-Manifold.Orientation.euclidean n) γ)
    {τ : ℝ → ℝ} {p : ℝ × Y.carrier} {τ' : ℝ} (hd : HasDerivAt τ τ' p.1) (hneg : τ' < 0)
    (hp : |τ p.1| < 1 / 2) :
    (Manifold.lineOrientation.prod Y.orientation).PreservesAt o
      (fun q : ℝ × Y.carrier => M.lift γ (M.collar (τ q.1, q.2))) p := by
  have hs := M.isRadialCollar.smooth (τ p.1, p.2) hp
  have hτn : (Manifold.lineOrientation.prod Y.orientation).PreservesAt
      (-(Manifold.lineOrientation.prod Y.orientation)) (Prod.map τ id) p := by
    rw [← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hd hneg _)
      (Y.orientation.preservesAt_id p.2) hd.differentiableAt.mdifferentiableAt mdifferentiableAt_id
  have hl : (-o).PreservesAt o (M.lift γ) (M.collar (τ p.1, p.2)) :=
    Manifold.Orientation.preservesAt_neg_left_iff.2
      (M.preservesAt_neg_lift ((hγ.1 _).mdifferentiableAt (by simp)) (hγ.2.2 _))
  exact Manifold.Orientation.PreservesAt.comp (g := M.lift γ)
    (f := fun q : ℝ × Y.carrier => M.collar (τ q.1, q.2)) hl
    (Manifold.Orientation.PreservesAt.comp (g := M.collar) (f := Prod.map τ id)
      (M.isRadialCollar.preserves (τ p.1, p.2) hp).neg hτn (hs.mdifferentiableAt (by simp))
      (hd.differentiableAt.mdifferentiableAt.prodMap mdifferentiableAt_id))
    ((M.isLocalDiffeomorphAt_lift (hγ.1 _)).mdifferentiableAt (by simp))
    ((hs.mdifferentiableAt (by simp)).comp p
      (hd.differentiableAt.mdifferentiableAt.prodMap mdifferentiableAt_id))

/-- Heights with a non-zero derivative of one sign give an injective band. -/
theorem injOn_band {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hγ : Injective γ)
    {τ : ℝ → ℝ} {J : Set ℝ} (hτ : InjOn τ J) (hJ : ∀ t ∈ J, |τ t| < 1 / 2) :
    InjOn (fun q : ℝ × Y.carrier => M.lift γ (M.collar (τ q.1, q.2))) {p | p.1 ∈ J} := by
  intro p hp q hq e
  have h := M.isRadialCollar.injOn (hJ _ hp) (hJ _ hq)
    (M.injOn_lift (hγ.injOn (s := univ)) (mem_univ _) (mem_univ _) e)
  exact Prod.ext (hτ hp hq (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

end RoundModel

/-- A global band: an orientation-preserving open embedding of `ℝ × N`. -/
def IsBand (o : Manifold.Orientation I X) {N : ClosedOrientedManifold m}
    (β : ℝ × N.carrier → X) : Prop :=
  IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ β ∧ Injective β ∧
    ∀ p, (Manifold.lineOrientation.prod N.orientation).PreservesAt o β p

/-- Two bands with disjoint images form a band of the disjoint union. -/
theorem IsBand.sum {N N' : ClosedOrientedManifold m} {β : ℝ × N.carrier → X}
    {β' : ℝ × N'.carrier → X} (h : IsBand o β) (h' : IsBand o β')
    (hd : Disjoint (range β) (range β')) :
    IsBand o (N := N.sum N') fun p =>
      Sum.elim (fun y => β (p.1, y)) (fun y => β' (p.1, y)) p.2 := by
  set B : ℝ × (N.sum N').carrier → X :=
    fun p => Sum.elim (fun y => β (p.1, y)) (fun y => β' (p.1, y)) p.2 with hB
  have hinl : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map id Sum.inl : ℝ × N.carrier → ℝ × (N.sum N').carrier) := fun p =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
      (isLocalDiffeomorphAt_inl p.2)
  have hinr : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map id Sum.inr : ℝ × N'.carrier → ℝ × (N.sum N').carrier) := fun p =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
      (isLocalDiffeomorphAt_inr p.2)
  have hl : ∀ t y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ B (t, Sum.inl y) :=
    fun t y => Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map id Sum.inl) (w := (t, y))
      (ψ := B) (hinl _) (h.1 (t, y))
  have hr : ∀ t y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ B (t, Sum.inr y) :=
    fun t y => Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map id Sum.inr) (w := (t, y))
      (ψ := B) (hinr _) (h'.1 (t, y))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, y | y⟩
    exacts [hl t y, hr t y]
  · rintro ⟨t, y | y⟩ ⟨s, z | z⟩ e
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (h.2.1 (e : β (t, y) = β (s, z)))
      rfl
    · exact (Set.disjoint_left.1 hd ⟨(t, y), rfl⟩ ⟨(s, z), (e : β (t, y) = β' (s, z)).symm⟩).elim
    · exact (Set.disjoint_left.1 hd ⟨(s, z), rfl⟩ ⟨(t, y), (e : β' (t, y) = β (s, z))⟩).elim
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (h'.2.1 (e : β' (t, y) = β' (s, z)))
      rfl
  · rintro ⟨t, y | y⟩
    · refine Manifold.Orientation.PreservesAt.of_comp_right
        (j := (Prod.map id Sum.inl : ℝ × N.carrier → ℝ × (N.sum N').carrier)) (w := (t, y))
        (ψ := B) ?_ (h.2.2 (t, y)) ((hl t y).contMDiffAt.mdifferentiableAt (by simp))
        ((hinl _).contMDiffAt.mdifferentiableAt (by simp))
      exact Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
        (Manifold.Orientation.preserves_inl _ _ _) mdifferentiableAt_id
        ((isLocalDiffeomorphAt_inl (n := ∞) _).contMDiffAt.mdifferentiableAt (by simp))
    · refine Manifold.Orientation.PreservesAt.of_comp_right
        (j := (Prod.map id Sum.inr : ℝ × N'.carrier → ℝ × (N.sum N').carrier)) (w := (t, y))
        (ψ := B) ?_ (h'.2.2 (t, y)) ((hr t y).contMDiffAt.mdifferentiableAt (by simp))
        ((hinr _).contMDiffAt.mdifferentiableAt (by simp))
      exact Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
        (Manifold.Orientation.preserves_inr _ _ _) mdifferentiableAt_id
        ((isLocalDiffeomorphAt_inr (n := ∞) _).contMDiffAt.mdifferentiableAt (by simp))

/-- The height `arctan t / 8`, which fills a band about zero. -/
def squash (t : ℝ) : ℝ :=
  Real.arctan t / 8

/-- The squashed height stays below one quarter. -/
theorem abs_squash_lt (t : ℝ) : |squash t| < 1 / 4 := by
  have h1 := Real.arctan_lt_pi_div_two t
  have h2 := Real.neg_pi_div_two_lt_arctan t
  have h3 := Real.pi_lt_four
  rw [squash, abs_lt]
  constructor <;> linarith

/-- The derivative of the squashed height. -/
theorem hasDerivAt_squash (t : ℝ) : HasDerivAt squash (1 / (1 + t ^ 2) / 8) t :=
  (Real.hasDerivAt_arctan t).div_const 8

/-- The squashed height has the sign of the height. -/
theorem squash_nonpos_iff {t : ℝ} : squash t ≤ 0 ↔ t ≤ 0 := by
  rw [squash, ← Real.arctan_le_arctan_iff (x := t) (y := 0), Real.arctan_zero]
  constructor <;> intro h <;> linarith

/-- The squashed height has the sign of the height. -/
theorem squash_nonneg_iff {t : ℝ} : 0 ≤ squash t ↔ 0 ≤ t := by
  rw [squash, ← Real.arctan_nonneg (x := t)]
  constructor <;> intro h <;> linarith

/-- The squashed height is one-to-one. -/
theorem injective_squash : Injective squash := fun a b e =>
  Real.arctan_strictMono.injective (by simpa [squash] using e)

/-- The squashed height is smooth. -/
theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  Real.contDiff_arctan.div_const 8

namespace RoundModel

variable (M : RoundModel n Y o) {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- The band about a positive embedding, inside first. -/
theorem band_pos (hγ : IsEmb (Manifold.Orientation.euclidean n) γ) :
    IsBand o fun p : ℝ × Y.carrier => M.lift γ (M.collar (squash p.1, p.2)) := by
  refine ⟨fun p => M.isLocalDiffeomorphAt_band hγ.1 contDiff_squash (hasDerivAt_squash _)
      (by positivity) ((abs_squash_lt _).trans (by norm_num)),
    injOn_univ.1 fun p _ q _ e => M.injOn_band hγ.2.1 (J := univ) injective_squash.injOn
      (fun t _ => (abs_squash_lt t).trans (by norm_num)) (mem_univ p.1) (mem_univ q.1) e,
    fun p => M.preservesAt_band_pos hγ (hasDerivAt_squash _) (by positivity)
      ((abs_squash_lt _).trans (by norm_num))⟩

/-- The band about a negative embedding, outside first. -/
theorem band_neg (hγ : IsEmb (-Manifold.Orientation.euclidean n) γ) :
    IsBand o fun p : ℝ × Y.carrier => M.lift γ (M.collar (-squash p.1, p.2)) := by
  have habs : ∀ t, |-squash t| < 1 / 2 := fun t =>
    (abs_neg _).trans_lt ((abs_squash_lt t).trans (by norm_num))
  have hne : ∀ t : ℝ, (-(1 / (1 + t ^ 2) / 8) : ℝ) < 0 := fun t => neg_lt_zero.2 (by positivity)
  refine ⟨fun p => M.isLocalDiffeomorphAt_band hγ.1 contDiff_squash.neg
      (hasDerivAt_squash _).neg (hne _).ne (habs _),
    injOn_univ.1 fun p _ q _ e => M.injOn_band hγ.2.1 (J := univ) (τ := fun t => -squash t)
      (neg_injective.comp injective_squash).injOn (fun t _ => habs t)
      (mem_univ p.1) (mem_univ q.1) e,
    fun p => M.preservesAt_band_neg hγ (hasDerivAt_squash _).neg (hne _) (habs _)⟩

end RoundModel

end HandleCalculus.RoundAlgebra

end BordismB
