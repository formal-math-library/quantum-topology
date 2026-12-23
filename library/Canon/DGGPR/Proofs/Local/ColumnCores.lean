/-
Surgeries whose cores miss a drawn graph and a column of a chart.
-/
import Canon.Bridge.Proofs.CGP.PresentationExistence
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.Skein.CompressInterval
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Substitution.GeneralPosition

/-!
# Surgeries off a column

A connected closed 3-manifold is surgery on a link of space so that a drawn graph and the solid
column of a chart are images of points of space off the link, when the graph meets the boundary
of the column in the middle plane only.

## Main definitions

* `DGGPR.Spanning.shortColumn`: the column `[0, 1]² × [-1/2, 3/2]`.

## Main results

* `DGGPR.Spanning.exists_positiveEmbedding_column`: the column as the image of a box of space.
* `DGGPR.Spanning.exists_surgery_off_column`: the surgery.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function Metric

noncomputable section

universe u

namespace DGGPR.Spanning

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard orientation of space, which the coordinates of Euclidean space keep. -/
private abbrev spaceManifoldOrientation :
    Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  (fun {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)}
    {o' : Manifold.Orientation (𝓡 3) E3} {f : ℝ × ℝ × ℝ → E3}
    (_ : o.PreservesAt o' f 0) => o) (preserves_ofCoords3 0)

/-- The column `[0, 1]² × [-1/2, 3/2]`, which lies in the slab of the column. -/
def shortColumn : Set (ℝ × ℝ × ℝ) :=
  Icc (0, 0, -(1 / 2)) (1, 1, 3 / 2)

theorem mem_shortColumn_iff {p : ℝ × ℝ × ℝ} :
    p ∈ shortColumn ↔ (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ Icc (-(1 / 2) : ℝ) (3 / 2) := by
  simp only [shortColumn, mem_Icc, Prod.le_def, unitSquare, mem_prod]
  tauto

theorem shortColumn_subset_columnSlab : shortColumn ⊆ columnSlab := fun p hp => by
  rw [mem_shortColumn_iff] at hp
  exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩

theorem Icc_subset_shortColumn : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ shortColumn :=
  Icc_subset_Icc ⟨le_rfl, le_rfl, by norm_num⟩ ⟨le_rfl, le_rfl, by norm_num⟩

/-- The coordinates of Euclidean space keep the standard orientation. -/
theorem preservesAt_coords3 (x : E3) :
    (Manifold.Orientation.euclidean 3).PreservesAt spaceManifoldOrientation Knot.coords3 x := by
  have h := Manifold.Orientation.PreservesAt.of_comp_right (ψ := Knot.coords3)
    (o'' := spaceManifoldOrientation) (preserves_ofCoords3 (Knot.coords3 x))
    ((Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => (Skein.coords3_ofCoords3 p).symm))
    Knot.coords3.differentiableAt.mdifferentiableAt
    Skein.ofCoords3.differentiableAt.mdifferentiableAt
  rwa [Skein.ofCoords3_coords3] at h

variable {X₀ : Canon.ClosedOrientedManifold 3}

open Canon in
/-- **The column as a box of space.** An orientation preserving chart on a neighbourhood of the
short column gives a positive embedding of space which, on the box `|x₀|, |x₂| ≤ 1`, `|x₁| ≤ 2`,
is the chart after the linear identification of the box with the column that carries the middle
plane to the middle plane. -/
theorem exists_positiveEmbedding_column {c : ℝ × ℝ × ℝ → X₀.carrier} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hsub : shortColumn ⊆ U) (hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ c U)
    (hinj : InjOn c U)
    (hor : ∀ p ∈ U, spaceManifoldOrientation.PreservesAt
      (Manifold.Orientation.ofOther X₀.orientation) c p) :
    ∃ φ : E3 → X₀.carrier, Skein.IsPositiveEmbedding X₀.orientation φ ∧
      ∀ x ∈ Skein.columnBox (-(1 + 1)) (1 + 1),
        φ x = c (1 / 2 + x 2 / 2, 1 / 2 + x 0 / 2, 1 / 2 + x 1 / 2) := by
  obtain ⟨δ, hδ, hball⟩ := (isCompact_Icc (a := ((0, 0, -(1 / 2)) : ℝ × ℝ × ℝ))
    (b := (1, 1, 3 / 2))).exists_thickening_subset_open hU hsub
  have hnear : ∀ p : ℝ × ℝ × ℝ, |p.1 - 1 / 2| < 1 / 2 + δ / 2 → |p.2.1 - 1 / 2| < 1 / 2 + δ / 2 →
      |p.2.2 - 1 / 2| < 1 + δ / 2 → p ∈ U := fun p h0 h1 h2 => by
    have key : ∀ {t w : ℝ}, 0 ≤ w → |t - 1 / 2| < w + δ / 2 →
        max (1 / 2 - w) (min (1 / 2 + w) t) ∈ Icc (1 / 2 - w) (1 / 2 + w) ∧
          |t - max (1 / 2 - w) (min (1 / 2 + w) t)| < δ := by
      intro t w hw ht
      obtain ⟨l, r⟩ := abs_lt.1 ht
      rcases le_total t (1 / 2 + w) with h | h
      · rw [min_eq_right h]
        rcases le_total (1 / 2 - w) t with h' | h'
        · rw [max_eq_right h', sub_self, abs_zero]
          exact ⟨⟨h', h⟩, hδ⟩
        · rw [max_eq_left h', abs_lt]
          exact ⟨⟨le_rfl, by linarith⟩, by linarith, by linarith⟩
      · rw [min_eq_left h, max_eq_right (by linarith), abs_lt]
        exact ⟨⟨by linarith, le_rfl⟩, by linarith, by linarith⟩
    obtain ⟨a0, b0⟩ := key (w := 1 / 2) (by norm_num) h0
    obtain ⟨a1, b1⟩ := key (w := 1 / 2) (by norm_num) h1
    obtain ⟨a2, b2⟩ := key zero_le_one h2
    generalize max (1 / 2 - 1 / 2) (min (1 / 2 + 1 / 2) p.1) = u at a0 b0
    generalize max (1 / 2 - 1 / 2) (min (1 / 2 + 1 / 2) p.2.1) = v at a1 b1
    generalize max (1 / 2 - 1) (min (1 / 2 + 1) p.2.2) = w at a2 b2
    refine hball (mem_thickening_iff.2 ⟨(u, v, w), ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩)
    rotate_right
    · simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨b0, b1, b2⟩
    all_goals simp only; linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]
  obtain ⟨f₀, hf₀, hf₀d, hm₀, hi₀⟩ := _root_.Skein.Bigon.exists_compressLineIcc
    (l := 1 / 2 - (1 / 2 + δ / 2)) (lo := 1 / 2 - 1 / 2) (hi := 1 / 2 + 1 / 2)
    (r := 1 / 2 + (1 / 2 + δ / 2)) (by linarith) (by linarith) (by linarith)
  obtain ⟨f₁, hf₁, hf₁d, hm₁, hi₁⟩ := _root_.Skein.Bigon.exists_compressLineIcc
    (l := 1 / 2 - (1 + δ / 2)) (lo := 1 / 2 - 1) (hi := 1 / 2 + 1)
    (r := 1 / 2 + (1 + δ / 2)) (by linarith) (by linarith) (by linarith)
  have hd₀ : ∀ t, ∃ d, 0 < d ∧ HasDerivAt f₀ d t := fun t =>
    ⟨_, hf₀d t, (hf₀.differentiable (by simp) t).hasDerivAt⟩
  have hd₁ : ∀ t, ∃ d, 0 < d ∧ HasDerivAt f₁ d t := fun t =>
    ⟨_, hf₁d t, (hf₁.differentiable (by simp) t).hasDerivAt⟩
  let g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (f₀ (1 / 2 + p.2.2 / 2), f₀ (1 / 2 + p.1 / 2), f₁ (1 / 2 + p.2.1 / 2))
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 1 / 2 + s / 2) (1 / 2) t := fun t => by
    simpa using ((hasDerivAt_id t).div_const 2).const_add (1 / 2)
  have hgs : ContDiff ℝ ∞ g :=
    (hf₀.comp (by fun_prop)).prodMk ((hf₀.comp (by fun_prop)).prodMk (hf₁.comp (by fun_prop)))
  have hgd : ∀ p, 0 < det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0))
      (fderiv ℝ g p (0, 0, 1)) := fun p => by
    obtain ⟨d0, hd0, e0⟩ := hd₀ (1 / 2 + p.2.2 / 2)
    obtain ⟨d1, hd1, e1⟩ := hd₀ (1 / 2 + p.1 / 2)
    obtain ⟨d2, hd2, e2⟩ := hd₁ (1 / 2 + p.2.1 / 2)
    have h2' : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2) _ p :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have h1' : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1) _ p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have h0' : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) _ p :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
    have k0 : HasDerivAt (fun t => f₀ (1 / 2 + t / 2)) _ p.2.2 := e0.comp p.2.2 (hlin p.2.2)
    have k1 : HasDerivAt (fun t => f₀ (1 / 2 + t / 2)) _ p.1 := e1.comp p.1 (hlin p.1)
    have k2 : HasDerivAt (fun t => f₁ (1 / 2 + t / 2)) _ p.2.1 := e2.comp p.2.1 (hlin p.2.1)
    have q0 := HasDerivAt.comp_hasFDerivAt (h₂ := fun t => f₀ (1 / 2 + t / 2))
      (f := fun q : ℝ × ℝ × ℝ => q.2.2) p k0 h2'
    have q1 := HasDerivAt.comp_hasFDerivAt (h₂ := fun t => f₀ (1 / 2 + t / 2))
      (f := fun q : ℝ × ℝ × ℝ => q.1) p k1 h0'
    have q2 := HasDerivAt.comp_hasFDerivAt (h₂ := fun t => f₁ (1 / 2 + t / 2))
      (f := fun q : ℝ × ℝ × ℝ => q.2.1) p k2 h1'
    have H : HasFDerivAt g _ p := q0.prodMk (q1.prodMk q2)
    rw [H.fderiv]
    simp [det3]
    positivity
  have hgmem : ∀ p, g p ∈ U := fun p => by
    refine hnear _ ?_ ?_ ?_ <;> rw [abs_lt] <;> simp only [g] <;> constructor <;>
      linarith [(hm₀ (1 / 2 + p.2.2 / 2)).1, (hm₀ (1 / 2 + p.2.2 / 2)).2,
        (hm₀ (1 / 2 + p.1 / 2)).1, (hm₀ (1 / 2 + p.1 / 2)).2, (hm₁ (1 / 2 + p.2.1 / 2)).1,
        (hm₁ (1 / 2 + p.2.1 / 2)).2]
  have hginj : Function.Injective g := fun p q h => by
    have hi : ∀ {f : ℝ → ℝ}, (∀ t, ∃ d, 0 < d ∧ HasDerivAt f d t) → Function.Injective f :=
      fun hf => (strictMono_of_deriv_pos fun t => by
        obtain ⟨d, hd, e⟩ := hf t
        rwa [e.deriv]).injective
    obtain ⟨h0, h12⟩ := Prod.mk.inj h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h12
    replace h0 := hi hd₀ h0
    replace h1 := hi hd₀ h1
    replace h2 := hi hd₁ h2
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith
  have hgc : ContDiff ℝ ∞ fun x : E3 => g (Knot.coords3 x) := hgs.comp Knot.coords3.contDiff
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => c (g (Knot.coords3 x)) :=
    hc.comp_contMDiff hgc.contMDiff fun x => hgmem _
  refine ⟨_, Skein.isPositiveEmbedding_of_isOrientationPreserving hsm
    (fun x y h => Knot.coords3_injective (hginj (hinj (hgmem _) (hgmem _) h))) ?_, fun x hx => ?_⟩
  · have h : (Manifold.Orientation.euclidean 3).Preserves
        (Manifold.Orientation.ofOther X₀.orientation) fun x => c (g (Knot.coords3 x)) := fun x => by
      refine (hor _ (hgmem _)).comp (f := fun x => g (Knot.coords3 x))
        ((preservesAt_space_of_det3_pos (hgd _)).comp (preservesAt_coords3 x)
          (hgs.differentiable (by simp) _).mdifferentiableAt
          Knot.coords3.differentiableAt.mdifferentiableAt)
        ((hc.contMDiffAt (hU.mem_nhds (hgmem _))).mdifferentiableAt (by simp))
        (hgc.differentiable (by simp) x).mdifferentiableAt
    have h' := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 h
    rwa [Manifold.Orientation.toOther_euclidean, Manifold.Orientation.toOther_ofOther] at h'
  · obtain ⟨h0, h2, h1, h1'⟩ := hx
    show c (g (Knot.coords3 x)) = _
    obtain ⟨l0, r0⟩ := abs_le.1 h0
    obtain ⟨l2, r2⟩ := abs_le.1 h2
    simp only [g, Knot.coords3_apply]
    rw [hi₀ _ ⟨by linarith, by linarith⟩,
      hi₀ _ ⟨by linarith, by linarith⟩,
      hi₁ _ ⟨by linarith, by linarith⟩]

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

open Canon in
/-- **A surgery off a drawn graph and a column.** If the graph of a drawing meets the boundary of
the short column of a chart in the middle plane only and each of its coupons lies inside or
outside the column, the manifold is surgery on a link of space so that the graph and the column
come from points of space off the link. -/
theorem exists_surgery_off_column [T2Space M] [ConnectedSpace M]
    {e : X₀.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (he : IsOrientationPreserving X₀.orientation o.toOther e)
    (P : InManifold.Drawing C o) {χ : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hsub : shortColumn ⊆ U) (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ U) (hinj : InjOn χ U)
    (hor : ∀ p ∈ U, spaceManifoldOrientation.PreservesAt o χ p)
    (hside : ∀ p ∈ shortColumn, χ p ∈ P.graph.support →
      (p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.2 ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) ∨
        p.1 = 1 / 2)
    (hcoupon : ∀ c, Disjoint (P.chart '' (P.diagram.plaque c '' unitSquare)) (χ '' shortColumn) ∨
      P.chart '' (P.diagram.plaque c '' unitSquare) ⊆ χ '' shortColumn) :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X₀.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X₀.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X₀.orientation τ ψ σ ∧
      ∀ y ∈ P.graph.support ∪ χ '' shortColumn,
        ∃ x ∉ L.toLink.image, e (ψ (toSphereThree x)) = y := by
  have : ConnectedSpace X₀.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨R⟩ := P.diagram.exists_realisation
  set G₀ := R.embedded P.diagram.colourLabelling (P.isEmbeddingOn_comp e.symm) P.support_subset_nhd
    P.diagram.not_isFree_empty with hG₀
  have himg : G₀.1.image = e.symm '' P.graph.support := by
    rw [hG₀, R.image_embedded, P.support_graph, image_image]
    rfl
  set oX := Manifold.Orientation.ofOther X₀.orientation
  have hes : o.Preserves oX e.symm := by
    have h := he.symm_diffeomorph
    rwa [← Manifold.Orientation.toOther_ofOther X₀.orientation,
      Manifold.Orientation.preserves_toOther_iff] at h
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (e.symm ∘ χ) U :=
    e.symm.contMDiff.comp_contMDiffOn hχ
  obtain ⟨φ, hφ, hφc⟩ := exists_positiveEmbedding_column hU hsub hcs
    (e.symm.injective.comp_injOn hinj) (fun p hp => (hes (χ p)).comp (hor p hp)
      (e.symm.mdifferentiable (by simp) _)
      ((hχ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)))
  set B := Skein.columnBox (-(1 + 1)) (1 + 1)
  have hmaps : ∀ x ∈ B,
      ((1 / 2 + x 2 / 2, 1 / 2 + x 0 / 2, 1 / 2 + x 1 / 2) : ℝ × ℝ × ℝ) ∈ shortColumn :=
    fun x hx => by
      obtain ⟨h0, h2, h1, h1'⟩ := hx
      obtain ⟨l0, r0⟩ := abs_le.1 h0
      obtain ⟨l2, r2⟩ := abs_le.1 h2
      refine mem_shortColumn_iff.2 ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
  have hbox : φ '' B = e.symm '' (χ '' shortColumn) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, mem_image_of_mem χ (hmaps x hx), (hφc x hx).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨⟨⟨a, a'⟩, b, b'⟩, z, z'⟩ := mem_shortColumn_iff.1 hp
      let x : E3 := !₂[2 * p.2.1 - 1, 2 * p.2.2 - 1, 2 * p.1 - 1]
      have hx : x ∈ B := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [x, abs_le, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        exacts [⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith]
      refine ⟨x, hx, (hφc x hx).trans (congrArg (e.symm ∘ χ) ?_)⟩
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  obtain ⟨L, τ, ψ₁, σ₁, k, hτ, g₁, hk, hclosed, hkσ, hkψ⟩ :=
    CGP.exists_surgeryGluing_curves X₀
  obtain ⟨D', hD', hdisj⟩ := G₀.1.exists_isotopy_off_column hφ one_pos
    (fun x hx hm => by
      rw [hφc x hx, himg, Function.comp_apply, (EquivLike.injective e.symm).mem_set_image] at hm
      rcases hside _ (hmaps x hx) hm with ⟨⟨a, a'⟩, ⟨b, b'⟩, z, z'⟩ | h
      · exact .inl ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩,
          abs_lt.2 ⟨by linarith, by linarith⟩⟩
      · exact .inr (by linarith))
    (fun c => by
      have hsq : G₀.1.coupon c '' Icc 0 1 =
          e.symm '' (P.chart '' (P.diagram.plaque c '' unitSquare)) := by
        show R.coupon (P.isEmbeddingOn_comp e.symm) P.support_subset_nhd c '' Icc 0 1 = _
        rw [show Icc (0 : ℝ × ℝ) 1 = unitSquare from Icc_prod_eq 0 1,
          image_congr (g := fun q => e.symm (P.chart (P.diagram.plaque c (shear (R.g c) q))))
            fun q hq => R.coupon_eq (P.isEmbeddingOn_comp e.symm) P.support_subset_nhd c hq]
        conv_rhs => rw [← (bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
          (R.isSquareShear.pos c)).image_eq]
        simp only [image_image]
      rw [hsq, hbox, disjoint_image_iff (EquivLike.injective e.symm)]
      exact (hcoupon c).imp id (image_mono (f := e.symm)))
    hk hclosed subset_rfl
  obtain ⟨D, rfl⟩ := hD'.exists_diffeomorph
  have g₂ := g₁.postcomp_diffeomorph D
    hD'.isCompactlyIsotopicToId.isOrientationPreserving
  refine ⟨L, τ, _, _, hτ, g₂, fun y hy => ?_⟩
  have hyT : e.symm y ∈ G₀.1.image ∪ φ '' B := by
    rw [himg, hbox, ← image_union]
    exact mem_image_of_mem _ hy
  have hoff : ∀ j t, D (k j t) ≠ e.symm y := fun j t h =>
    disjoint_left.1 hdisj hyT (h ▸ mem_image_of_mem D (mem_iUnion.2 ⟨j, t, rfl⟩))
  rcases g₂.cover (e.symm y) with ⟨q, hq, hqy⟩ | ⟨i, t, hit⟩
  · have hn : q ≠ SphereThree.northPole := fun h => by
      refine hoff (.inr ()) 0 ?_
      rw [hkψ 0, ← h]
      exact hqy
    refine ⟨ofSphereThree q, fun h => hq ⟨_, h, toSphereThree_ofSphereThree hn⟩, ?_⟩
    rw [toSphereThree_ofSphereThree hn, hqy, e.apply_symm_apply]
  · exact absurd (by rw [hkσ i t]; exact hit) (hoff (.inl i) t)

end DGGPR.Spanning

end
