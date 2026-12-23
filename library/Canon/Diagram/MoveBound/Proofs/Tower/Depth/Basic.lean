/-
The depth of a space: the length of its chains of cuts.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The depth of a space

A chain of cuts in a space `Y` is what cutting a piece of `Y` again and again leaves when after
each cut the boundary is compressed completely: connected compact 3-manifolds, each inside the one
before, π₁-injective in `Y`, with π₁-injective boundary without spheres, and on each a map to the
circle with no lift on its boundary and with a lift on the next.  Such a map comes from a surface
whose rim is not null in homology of the boundary.  The depth is the greatest length of a chain.

## Main definitions

* `LowDimensionalTopology.Tower.edgeSet`, `LowDimensionalTopology.Tower.IsCutStage`, `LowDimensionalTopology.Tower.IsCutChain`
* `LowDimensionalTopology.Tower.HasDepthLE`

## Main results

* `LowDimensionalTopology.Tower.HasDepthLE.of_homeomorph`: the depth is a topological invariant.
* `LowDimensionalTopology.Tower.HasDepthLE.of_discsRetreat`: it does not grow in a π₁-injective subspace.
* `LowDimensionalTopology.Tower.HasDepthLE.exists_lt_of_step`: it falls with each cut.
-/

open Set Metric Topology
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The boundary of a subset as a 3-manifold, as a subset of the space. -/
def edgeSet (X : Set Y) : Set Y :=
  Subtype.val '' TopManifold.boundary 3 X

/-- The edge lies in the set. -/
theorem edgeSet_subset (X : Set Y) : edgeSet X ⊆ X := fun _ ⟨x, _, hx⟩ => hx ▸ x.2

/-- A stage: a compact connected 3-manifold, π₁-injective in the space, with π₁-injective boundary
without spheres. -/
structure IsCutStage (X : Set Y) : Prop where
  isCompact : IsCompact X
  isConnected : IsConnected X
  isManifold : TopManifold.IsTopologicalManifold 3 X
  discsRetreat : DiscsRetreat univ X
  discsRetreat_edge : DiscsRetreat X (edgeSet X)
  not_sphere : ∀ x ∈ edgeSet X, IsEmpty (connectedComponentIn (edgeSet X) x ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The sets `X 0, …, X n` form a chain of cuts with the maps `g j` to the circle: stages, each in
the one before, `g j` with a lift on `X (j + 1)` and none on the edge of `X j`. -/
structure IsCutChain (X : ℕ → Set Y) (g : ℕ → Y → Circle) (n : ℕ) : Prop where
  isCutStage : ∀ j ≤ n, IsCutStage (X j)
  nested : ∀ j < n, X (j + 1) ⊆ X j
  continuousOn : ∀ j < n, ContinuousOn (g j) (X j)
  exists_lift_succ : ∀ j < n, ∃ θ : Y → ℝ,
    ContinuousOn θ (X (j + 1)) ∧ ∀ x ∈ X (j + 1), Circle.exp (θ x) = g j x
  not_exists_lift_edge : ∀ j < n, ¬ ∃ θ : Y → ℝ,
    ContinuousOn θ (edgeSet (X j)) ∧ ∀ x ∈ edgeSet (X j), Circle.exp (θ x) = g j x

/-- Every chain of cuts in the space has length at most `d`. -/
def HasDepthLE (Y : Type*) [TopologicalSpace Y] (d : ℕ) : Prop :=
  ∀ (X : ℕ → Set Y) (g : ℕ → Y → Circle) (n : ℕ), IsCutChain X g n → n ≤ d

section Image

variable {X S T : Set Y} {e : Y → Z}

/-- An embedding of a set maps it homeomorphically onto its image. -/
theorem exists_homeomorph_image (he : IsEmbedding (X.domRestrict e)) :
    ∃ φ : X ≃ₜ e '' X, ∀ x : X, (φ x : Z) = e x :=
  ⟨he.toHomeomorph.trans (Homeomorph.setCongr (Set.range_domRestrict e X)), fun _ => rfl⟩

/-- An embedding of a set carries its edge to the edge of the image. -/
theorem edgeSet_image (he : IsEmbedding (X.domRestrict e)) :
    edgeSet (e '' X) = e '' edgeSet X := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_image he
  rw [edgeSet, edgeSet, ← TopManifold.image_boundary φ, image_image, image_image]
  exact image_congr fun x _ => hφ x

/-- Discs retreat in the image of an embedded set as in the set. -/
theorem discsRetreat_image (he : IsEmbedding (T.domRestrict e)) (hST : S ⊆ T)
    (h : DiscsRetreat T S) : DiscsRetreat (e '' T) (e '' S) := by
  intro f hf hfT hfS
  obtain ⟨φ, hφ⟩ := exists_homeomorph_image he
  have hmem : ∀ z : ℂ, f (discRetraction z) ∈ e '' T := fun z => hfT (discRetraction_mem z)
  let f₀ : ℂ → Y := fun z => (φ.symm ⟨_, hmem z⟩ : T)
  have hf₀ : Continuous f₀ := continuous_subtype_val.comp (φ.symm.continuous.comp
    ((hf.comp_continuous continuous_discRetraction discRetraction_mem).subtype_mk _))
  have hef : ∀ z, e (f₀ z) = f (discRetraction z) := fun z => by
    rw [← hφ]
    simp
  obtain ⟨f', hf', hf'S, heq⟩ := h f₀ hf₀.continuousOn (fun z _ => (φ.symm _).2) fun z hz => by
    obtain ⟨s, hs, hsz⟩ := hfS hz
    have h1 : e (f₀ z) = e s := by
      rw [hef, discRetraction_of_mem (sphere_subset_closedBall hz), hsz]
    have h2 := congrArg Subtype.val
      (he.injective (a₁ := ⟨f₀ z, (φ.symm _).2⟩) (a₂ := ⟨s, hST hs⟩) h1)
    simp only at h2
    exact h2 ▸ hs
  refine ⟨e ∘ f', ?_, fun z hz => mem_image_of_mem e (hf'S hz), fun z hz => ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.2 he.continuous).comp hf'
      fun z hz => hST (hf'S hz)
  · rw [Function.comp_apply, heq hz, hef, discRetraction_of_mem (sphere_subset_closedBall hz)]

/-- An embedding of a set keeps its edge free of spheres. -/
theorem not_sphere_image (he : IsEmbedding (X.domRestrict e))
    (hX : ∀ x ∈ edgeSet X, IsEmpty (connectedComponentIn (edgeSet X) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∀ x ∈ edgeSet (e '' X), IsEmpty (connectedComponentIn (edgeSet (e '' X)) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [edgeSet_image he]
  rintro _ ⟨x, hx, rfl⟩
  have hr : IsEmbedding ((edgeSet X).domRestrict e) :=
    he.comp (IsEmbedding.inclusion (edgeSet_subset X))
  obtain ⟨φ, hφ⟩ := exists_homeomorph_image hr
  have hcomp : connectedComponentIn (e '' edgeSet X) (e x) =
      e '' connectedComponentIn (edgeSet X) x := by
    refine subset_antisymm (fun z hz => ?_)
      ((isPreconnected_connectedComponentIn.image _ ((continuousOn_iff_continuous_domRestrict.2
        hr.continuous).mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
          (mem_image_of_mem e (mem_connectedComponentIn hx))
          (image_mono (connectedComponentIn_subset _ _)))
    obtain ⟨y, hy, rfl⟩ := connectedComponentIn_subset _ _ hz
    rw [connectedComponentIn_eq_image (mem_image_of_mem e hx)] at hz
    obtain ⟨w, hw, hwy⟩ := hz
    refine mem_image_of_mem e ?_
    rw [connectedComponentIn_eq_image hx]
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    have h1 : φ.symm w ∈ connectedComponent (⟨x, hx⟩ : edgeSet X) := by
      have h2 := φ.symm.continuous.image_connectedComponent_subset _ (mem_image_of_mem φ.symm hw)
      rwa [show φ.symm ⟨e x, mem_image_of_mem e hx⟩ = ⟨x, hx⟩ from
        φ.symm_apply_eq.2 (Subtype.ext (hφ ⟨x, hx⟩).symm)] at h2
    rwa [show φ.symm w = ⟨y, hy⟩ from φ.symm_apply_eq.2 (Subtype.ext (hwy.trans (hφ ⟨y, hy⟩).symm))]
      at h1
  obtain ⟨ψ, -⟩ := exists_homeomorph_image (X := connectedComponentIn (edgeSet X) x)
    (hr.comp (IsEmbedding.inclusion (connectedComponentIn_subset _ _)))
  exact ⟨fun q => (hX x hx).false
    ((ψ.trans (Homeomorph.setCongr hcomp.symm)).trans q)⟩

/-- An embedding of a stage gives a stage when discs of the target retreat into its image. -/
theorem IsCutStage.image (hX : IsCutStage X) (he : IsEmbedding (X.domRestrict e))
    (hr : DiscsRetreat univ (e '' X)) : IsCutStage (e '' X) where
  isCompact := hX.isCompact.image_of_continuousOn
    (continuousOn_iff_continuous_domRestrict.2 he.continuous)
  isConnected := hX.isConnected.image _ (continuousOn_iff_continuous_domRestrict.2 he.continuous)
  isManifold := hX.isManifold.of_homeomorph (exists_homeomorph_image he).choose
  discsRetreat := hr
  discsRetreat_edge := by
    rw [edgeSet_image he]
    exact discsRetreat_image he (edgeSet_subset X) hX.discsRetreat_edge
  not_sphere := not_sphere_image he hX.not_sphere

/-- A map to the circle with a lift on a set gives one on every set mapped into it. -/
theorem exists_lift_comp {A : Set Y} {B : Set Z} {r : Z → Y} {f : Y → Circle} {f' : Z → Circle}
    (hr : ContinuousOn r B) (hrA : MapsTo r B A) (hf : ∀ z ∈ B, f' z = f (r z))
    (h : ∃ θ : Y → ℝ, ContinuousOn θ A ∧ ∀ y ∈ A, Circle.exp (θ y) = f y) :
    ∃ θ : Z → ℝ, ContinuousOn θ B ∧ ∀ z ∈ B, Circle.exp (θ z) = f' z := by
  obtain ⟨θ, hθ, hθf⟩ := h
  exact ⟨θ ∘ r, hθ.comp hr hrA, fun z hz => (hθf _ (hrA hz)).trans (hf z hz).symm⟩

/-- **Chains go along an embedding into whose image discs retreat.** -/
theorem IsCutChain.image {X : ℕ → Set Y} {g : ℕ → Y → Circle} {n : ℕ} [Nonempty Y]
    (hc : IsCutChain X g n) (he : IsEmbedding e) (hr : DiscsRetreat univ (range e)) :
    IsCutChain (fun j => e '' X j) (fun j => g j ∘ Function.invFun e) n := by
  have hres : ∀ A : Set Y, IsEmbedding (A.domRestrict e) := fun A => he.comp .subtypeVal
  have hinv : ∀ A : Set Y, ContinuousOn (Function.invFun e) (e '' A) := fun A => by
    obtain ⟨φ, hφ⟩ := exists_homeomorph_image (hres A)
    refine continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp φ.symm.continuous).congr fun z => ?_)
    obtain ⟨y, rfl⟩ := φ.surjective z
    simp [hφ, Function.leftInverse_invFun he.injective (y : Y)]
  refine ⟨fun j hj => (hc.isCutStage j hj).image (hres _) ?_,
    fun j hj => image_mono (hc.nested j hj),
    fun j hj => (hc.continuousOn j hj).comp (hinv _) ?_, fun j hj => ?_, fun j hj h => ?_⟩
  · refine hr.trans ?_ (image_subset_range e (X j))
    rw [← image_univ]
    exact discsRetreat_image (hres univ) (subset_univ _) (hc.isCutStage j hj).discsRetreat
  · rintro _ ⟨y, hy, rfl⟩
    rwa [Function.leftInverse_invFun he.injective y]
  · refine exists_lift_comp (hinv _) ?_ (fun z hz => rfl) (hc.exists_lift_succ j hj)
    rintro _ ⟨y, hy, rfl⟩
    rwa [Function.leftInverse_invFun he.injective y]
  · rw [edgeSet_image (hres _)] at h
    refine hc.not_exists_lift_edge j hj (exists_lift_comp he.continuous.continuousOn
      (fun y hy => mem_image_of_mem e hy) (fun y _ => ?_) h)
    simp [Function.leftInverse_invFun he.injective y]

/-- The depth does not grow in a subspace into which discs retreat. -/
theorem HasDepthLE.of_isEmbedding {d : ℕ} (h : HasDepthLE Z d) (he : IsEmbedding e)
    (hr : DiscsRetreat univ (range e)) : HasDepthLE Y d := by
  intro X g n hc
  have : Nonempty Y := ⟨(hc.isCutStage 0 n.zero_le).isConnected.nonempty.some⟩
  exact h _ _ n (hc.image he hr)

end Image

/-- **The depth is a topological invariant.** -/
theorem HasDepthLE.of_homeomorph {d : ℕ} (h : HasDepthLE Y d) (e : Y ≃ₜ Z) : HasDepthLE Z d := by
  refine h.of_isEmbedding e.symm.isEmbedding ?_
  rw [e.symm.surjective.range_eq]
  exact fun f hf _ _ => ⟨f, hf, fun _ _ => mem_univ _, fun _ _ => rfl⟩

/-- **The depth does not grow in a π₁-injective subspace.** -/
theorem HasDepthLE.of_discsRetreat {d : ℕ} {M P : Set Y} (h : HasDepthLE M d) (hPM : P ⊆ M)
    (hr : DiscsRetreat M P) : HasDepthLE P d := by
  refine h.of_isEmbedding (IsEmbedding.inclusion hPM) ?_
  intro f hf _ hfP
  obtain ⟨f', hf', hf'P, he⟩ := hr (fun z => (f z : Y))
    (continuous_subtype_val.comp_continuousOn hf)
    (fun z _ => (f z).2) fun z hz => by
      obtain ⟨p, hp⟩ := hfP hz
      show (f z : Y) ∈ P
      rw [← show (p : Y) = (f z : Y) from congrArg Subtype.val hp]
      exact p.2
  have hm : ∀ z : ℂ, f' (discRetraction z) ∈ P := fun z => hf'P (discRetraction_mem z)
  refine ⟨fun z => inclusion hPM ⟨_, hm z⟩,
    ((continuous_inclusion hPM).comp ((hf'.comp_continuous continuous_discRetraction
      discRetraction_mem).subtype_mk _)).continuousOn, fun z _ => mem_range_self _,
    fun z hz => Subtype.ext ?_⟩
  show f' (discRetraction z) = f z
  rw [discRetraction_of_mem (sphere_subset_closedBall hz)]
  exact he hz

/-- A chain with a further stage in front. -/
theorem IsCutChain.cons {X : ℕ → Set Y} {g : ℕ → Y → Circle} {n : ℕ} {X₀ : Set Y}
    {g₀ : Y → Circle} (hc : IsCutChain X g n) (h₀ : IsCutStage X₀) (hsub : X 0 ⊆ X₀)
    (hg₀ : ContinuousOn g₀ X₀)
    (hlift : ∃ θ : Y → ℝ, ContinuousOn θ (X 0) ∧ ∀ x ∈ X 0, Circle.exp (θ x) = g₀ x)
    (hno : ¬ ∃ θ : Y → ℝ,
      ContinuousOn θ (edgeSet X₀) ∧ ∀ x ∈ edgeSet X₀, Circle.exp (θ x) = g₀ x) :
    IsCutChain (fun j => j.casesOn X₀ X) (fun j => j.casesOn g₀ g) (n + 1) where
  isCutStage
    | 0, _ => h₀
    | j + 1, hj => hc.isCutStage j (by omega)
  nested
    | 0, _ => hsub
    | j + 1, hj => hc.nested j (by omega)
  continuousOn
    | 0, _ => hg₀
    | j + 1, hj => hc.continuousOn j (by omega)
  exists_lift_succ
    | 0, _ => hlift
    | j + 1, hj => hc.exists_lift_succ j (by omega)
  not_exists_lift_edge
    | 0, _ => hno
    | j + 1, hj => hc.not_exists_lift_edge j (by omega)

/-- **The depth falls with each cut**: if the whole space is a stage, `g` has no lift on its edge
and a lift on the stage `Z`, then the depth of `Z` is less. -/
theorem HasDepthLE.exists_lt_of_step {d : ℕ} {Z : Set Y} {g : Y → Circle} (h : HasDepthLE Y d)
    (hY : IsCutStage (univ : Set Y)) (hZ : IsCutStage Z) (hg : Continuous g)
    (hlift : ∃ θ : Y → ℝ, ContinuousOn θ Z ∧ ∀ x ∈ Z, Circle.exp (θ x) = g x)
    (hno : ¬ ∃ θ : Y → ℝ, ContinuousOn θ (edgeSet (univ : Set Y)) ∧
      ∀ x ∈ edgeSet (univ : Set Y), Circle.exp (θ x) = g x) :
    ∃ e < d, HasDepthLE Z e := by
  have h₁ : 1 ≤ d := h _ _ _ ((IsCutChain.mk (X := fun _ => Z) (g := fun _ => g) (n := 0)
    (fun _ _ => hZ) (fun j hj => absurd hj j.not_lt_zero) (fun j hj => absurd hj j.not_lt_zero)
    (fun j hj => absurd hj j.not_lt_zero) (fun j hj => absurd hj j.not_lt_zero)).cons
    hY (subset_univ Z) hg.continuousOn hlift hno)
  refine ⟨d - 1, by omega, fun X g' n hc => ?_⟩
  have : Nonempty Z := ⟨(hc.isCutStage 0 n.zero_le).isConnected.nonempty.some⟩
  have hc' := hc.image IsEmbedding.subtypeVal (by rw [Subtype.range_coe]; exact hZ.discsRetreat)
  have hn := h _ _ _ (hc'.cons hY (subset_univ _) hg.continuousOn
    (exists_lift_comp (r := id) continuousOn_id
      (fun x hx => Subtype.coe_image_subset Z (X 0) hx) (fun x _ => rfl) hlift) hno)
  omega

end LowDimensionalTopology.Tower
