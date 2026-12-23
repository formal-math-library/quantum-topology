/-
Lifts of planes and of curves through a double covering, and crossing charts from them.
-/
import Canon.Lemmas.BranchedCover.Sheets
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# Planes and curves off the branch set

Near a point off the branch set an embedded lift of a curve is the whole preimage of the curve,
and an embedded plane has two lifts, each open in the preimage.  A plane in a surface in which two
sets are, near the origin, the two axes gives a crossing chart.

## Main results

* `BranchedCover.eventually_mem_range_iff`: a lift of a curve near one of its points.
* `BranchedCover.lifts_eqOn`: lifts equal at a point.
* `BranchedCover.exists_plane_lift`: the lift of a plane through a point.
* `BranchedCover.exists_isCrossingChart_of_plane`: the crossing chart of a plane.
-/

open Set Topology Filter Metric Manifold3

noncomputable section

namespace BranchedCover

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- **A lift near one of its points.**  Off the branch set a lift of an embedded map takes, near
one of its values, all points over the image of the map. -/
theorem eventually_mem_range_iff (h : IsDoubleBranchedCover p B) {A : Type*} [TopologicalSpace A]
    {γ : A → M} {c : A → X} (hc : IsEmbedding c) (hγ : Continuous γ) (hp : ∀ a, p (γ a) = c a)
    {a : A} (ha : c a ∉ B) :
    ∀ᶠ y in 𝓝 (γ a), y ∈ range γ ↔ p y ∈ range c := by
  have cov : IsCoveringMapOn p Bᶜ := fun x hx => (h.1 x hx).to_isEvenlyCovered_preimage
  obtain ⟨e, hmem, he⟩ := cov.isLocalHomeomorphOn (γ a) (show p (γ a) ∈ Bᶜ from (hp a).symm ▸ ha)
  obtain ⟨V, hV, hVsub⟩ : ∃ V ∈ 𝓝 (c a), c ⁻¹' V ⊆ γ ⁻¹' e.source := by
    have : γ ⁻¹' e.source ∈ 𝓝 a := hγ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hmem)
    rwa [hc.isInducing.nhds_eq_comap, mem_comap] at this
  have hpV : p ⁻¹' V ∈ 𝓝 (γ a) :=
    (continuous_of_isDoubleBranchedCover h).continuousAt.preimage_mem_nhds ((hp a).symm ▸ hV)
  filter_upwards [e.open_source.mem_nhds hmem, hpV] with y hy hyV
  refine ⟨?_, ?_⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, (hp b).symm⟩
  · rintro ⟨b, hb⟩
    have hbs : γ b ∈ e.source := hVsub (show c b ∈ V from hb ▸ hyV)
    exact ⟨b, e.injOn hbs hy (by rw [← he, hp, hb])⟩

/-- Two lifts, continuous on a preconnected set, of one map off the branch set which agree at a
point agree on the set. -/
theorem lifts_eqOn (h : IsDoubleBranchedCover p B) {A : Type*} [TopologicalSpace A] {S : Set A}
    (hS : IsPreconnected S) {σ τ : A → M} (hσ : ContinuousOn σ S) (hτ : ContinuousOn τ S)
    (he : ∀ a ∈ S, p (σ a) = p (τ a)) (hB : ∀ a ∈ S, p (σ a) ∉ B) {a : A} (ha : a ∈ S)
    (hat : σ a = τ a) : EqOn σ τ S := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hB' : ∀ z : S, τ z ∈ p ⁻¹' Bᶜ := fun z => by
    rw [mem_preimage, ← he _ z.2]
    exact hB _ z.2
  have h1 := (isCoveringMap_restrictPreimage h).eq_of_comp_eq
    (g₁ := fun z : S => (⟨σ z, hB _ z.2⟩ : p ⁻¹' Bᶜ)) (g₂ := fun z => ⟨τ z, hB' z⟩)
    (hσ.domRestrict.subtype_mk _) (hτ.domRestrict.subtype_mk _)
    (funext fun z => Subtype.ext (he _ z.2)) ⟨a, ha⟩ (Subtype.ext hat)
  exact fun x hx => congrArg Subtype.val (congrFun h1 ⟨x, hx⟩)

/-- **The lift of a plane.**  Through each point over the origin of an embedded plane off the
branch set there is an embedded lift of the plane, open in the preimage of the plane. -/
theorem exists_plane_lift (h : IsDoubleBranchedCover p B) {c : ℂ → X} (hc : IsEmbedding c)
    (hB : ∀ z, c z ∉ B) {y : M} (hy : p y = c 0) :
    ∃ G : ℂ → M, IsEmbedding G ∧ G 0 = y ∧ (∀ z, p (G z) = c z) ∧
      ∃ W, IsOpen W ∧ range G = W ∩ p ⁻¹' range c := by
  obtain ⟨s, hs, -, hall⟩ := exists_sheets_of_map h ⟨c, hc.continuous⟩ hB
  obtain ⟨i, hi⟩ := hall y 0 hy
  have hpc : p ∘ s i = c := funext (hs i)
  have hG : IsEmbedding (s i) :=
    IsEmbedding.of_comp (s i).continuous (continuous_of_isDoubleBranchedCover h) (hpc ▸ hc)
  refine ⟨s i, hG, hi, hs i, interior {x | x ∈ range (s i) ↔ p x ∈ range c}, isOpen_interior,
    Subset.antisymm ?_ fun x hx => (interior_subset hx.1).2 hx.2⟩
  rintro _ ⟨z, rfl⟩
  exact ⟨mem_interior_iff_mem_nhds.2
    (eventually_mem_range_iff h hc (s i).continuous (hs i) (hB z)), z, (hs i z).symm⟩

/-- **The chart of a plane.**  A plane open in a surface in which, near the origin, two sets are
the real and the imaginary axis gives a crossing chart at the origin. -/
theorem exists_isCrossingChart_of_plane {S A B' : Set M} {G : ℂ → M} (hG : IsEmbedding G)
    {W : Set M} (hW : IsOpen W) (hGS : range G = W ∩ S)
    (hAB : ∀ᶠ z in 𝓝 0, (G z ∈ A ↔ z.im = 0) ∧ (G z ∈ B' ↔ z.re = 0)) :
    ∃ cc, IsCrossingChart S A B' (G 0) cc := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hAB
  let T : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero r hr.ne'
  let G' : ℂ → S := fun z => ⟨G (T z), (hGS.le (mem_range_self _)).2⟩
  have hG' : IsOpenEmbedding G' := by
    refine ⟨IsEmbedding.of_comp (f := G') ((hG.continuous.comp T.continuous).subtype_mk _)
      continuous_subtype_val (hG.comp T.isEmbedding), isOpen_induced_iff.2 ⟨W, hW, ?_⟩⟩
    ext ⟨x, hx⟩
    constructor
    · intro hxW
      obtain ⟨z, rfl⟩ := hGS.ge ⟨hxW, hx⟩
      exact ⟨T.symm z, Subtype.ext (congrArg G (T.apply_symm_apply z))⟩
    · rintro ⟨z, e⟩
      have : G (T z) = x := congrArg Subtype.val e
      exact this ▸ (hGS.le (mem_range_self _)).1
  have : Nonempty ℂ := ⟨0⟩
  let cc := ((hG'.toOpenPartialHomeomorph G').restrOpen (ball 0 1) isOpen_ball).symm
  have hsymm : ∀ z, ((cc.symm z : S) : M) = G (r • z) := fun z => rfl
  refine ⟨cc, by simp [cc], by rw [hsymm, smul_zero], fun z hz => ?_⟩
  have hrz : r • z ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hz
  obtain ⟨h1, h2⟩ := hball _ hrz
  rw [hsymm, h1, h2]
  simp [hr.ne']

end BranchedCover
