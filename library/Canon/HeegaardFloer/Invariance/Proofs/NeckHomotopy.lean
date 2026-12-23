/-
The homotopy from the path of a long neck model to the complex structure that follows the scaling
of the path of the diagram.
-/
import Canon.HeegaardFloer.Invariance.Proofs.NeckModels
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.CrossingFields
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.NeckScaling
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.PushedFrames
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Scaling a long neck

Where two points of a tuple of the model are inside the unit circle of the neck the path of the
model must not be scaled, as `Θ` is not holomorphic there; where at most one point is inside the
circle of radius three `Θ` is gluing and scaling the path of the model scales that of the diagram.
In between the path of the diagram is `i`.  A cut-off between the two sets thus gives a homotopy
of paths of the model to `i` near the tori that `Θ` carries from the scalings of the path of the
diagram (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, §10).

## Main results

* `HeegaardFloer.NeckSigns.exists_pushDeriv_glue`: on the outer tuples `Θ` is holomorphic.
* `HeegaardFloer.NeckSigns.exists_neckHomotopy`: the homotopy.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FarFloer.Signs (pushDeriv exists_mfderiv_eq_mul isTamedPath_of_isPath scaleToI_pair)

open scoped Manifold ContDiff NNReal

noncomputable section

namespace HeegaardFloer.NeckSigns

open Classical in
/-- The tuples with at least two points in an open set form an open set, those with at least two
points in a closed set a closed one. -/
theorem isOpen_and_isClosed_two_le_countP {S : Type*} [TopologicalSpace S] {d : ℕ} (U : Set S) :
    (IsOpen U → IsOpen {x : SymmetricProductSpace S d | 2 ≤ (points x).countP (· ∈ U)}) ∧
      (IsClosed U → IsClosed {x : SymmetricProductSpace S d | 2 ≤ (points x).countP (· ∈ U)}) := by
  have h : SymmetricProductSpace.mk ⁻¹'
      {x : SymmetricProductSpace S d | 2 ≤ (points x).countP (· ∈ U)} =
      ⋃ i : Fin d, ⋃ j ∈ {j : Fin d | j ≠ i}, {p | p i ∈ U ∧ p j ∈ U} := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [points_mk, ← Fin.univ_val_map, Multiset.countP_map]
    show 1 < (Finset.univ.filter fun i => p i ∈ U).card ↔ _
    rw [Finset.one_lt_card]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, j, hj, hij⟩
      exact ⟨i, j, hij.symm, hi, hj⟩
    · rintro ⟨i, j, hij, hi, hj⟩
      exact ⟨i, hi, j, hj, hij.symm⟩
  refine ⟨fun hU => isQuotientMap_mk.isOpen_preimage.1 (h ▸ ?_),
    fun hU => isQuotientMap_mk.isClosed_preimage.1 (h ▸ ?_)⟩
  · exact isOpen_iUnion fun i => isOpen_biUnion fun j _ =>
      (hU.preimage (continuous_apply i)).inter (hU.preimage (continuous_apply j))
  · exact isClosed_iUnion_of_finite fun i => Set.Finite.isClosed_biUnion (Set.toFinite _) fun j _ =>
      (hU.preimage (continuous_apply i)).inter (hU.preimage (continuous_apply j))

open Classical in
/-- **A cut-off between the tuples with two points inside the unit circle of a neck and those with
at most one inside the circle of radius three**, zero near tuples with at most one point inside a
larger circle. -/
theorem exists_sideCutoff {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [Nonempty X] [CompactSpace X] {c c₀ : BoundaryCoordinates X 1} [CompactSpace (ModelSurface c)]
    {l : ℝ} {m : ℕ}
    (hs : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1)
    {E : Set (SymmetricProductSpace (ModelSurface c) m)}
    (hE : ∀ y ∈ E, (points y).countP (· ∈ innerSide c c₀ (7 / 2)) ≤ 1) :
    ∃ ν : SymmetricProductSpace (ModelSurface c) m → ℝ,
      ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℝ) ∞ ν ∧ (∀ y, ν y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, 2 ≤ (points y).countP (· ∈ innerSide c c₀ 1) → ν y = 1) ∧
      (∀ y, (points y).countP (· ∈ innerSide c c₀ 3) ≤ 1 → ν y = 0) ∧
      ∀ᶠ y in 𝓝ˢ E, ν y = 0 := by
  have : CompactSpace (SymmetricProductSpace (ModelSurface c) m) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  -- a closed side lies in each larger one
  have hsub : ∀ {r r' : ℝ}, 4 * l ≤ r → r < r' → r < 4 →
      closure (innerSide c c₀ r) ⊆ innerSide c c₀ r' := by
    intro r r' hr hrr hr4 z hz
    rw [closure_eq_self_union_frontier] at hz
    rcases hz with (h | ⟨q, ⟨hq, hq0, hqr⟩, rfl⟩) | hz
    · exact Or.inl h
    · exact Or.inr ⟨q, ⟨hq, hq0, ball_subset_ball hrr.le hqr⟩, rfl⟩
    · obtain ⟨q, ⟨hq, hq0, hqr⟩, rfl⟩ := hs.frontier_innerSide hr hr4 hz
      exact Or.inr ⟨q, ⟨hq, hq0, mem_ball_zero_iff.2 (mem_sphere_zero_iff_norm.1 hqr ▸ hrr)⟩, rfl⟩
  have hle : ∀ {U V : Set (ModelSurface c)}, U ⊆ V →
      ∀ y : SymmetricProductSpace (ModelSurface c) m,
        (points y).countP (· ∈ U) ≤ (points y).countP (· ∈ V) := fun h y => by
    rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
    exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun a ha => h ha)
  set F₀ := {y : SymmetricProductSpace (ModelSurface c) m |
    (points y).countP (· ∈ innerSide c c₀ 3) ≤ 1} with hF₀
  set F₁ := {y : SymmetricProductSpace (ModelSurface c) m |
    2 ≤ (points y).countP (· ∈ closure (innerSide c c₀ 1))} with hF₁
  have hF₀c : IsClosed F₀ := by
    rw [← isOpen_compl_iff]
    convert (isOpen_and_isClosed_two_le_countP (d := m) _).1 (isOpen_innerSide c c₀ 3) using 1
    ext y
    simp only [hF₀, mem_compl_iff, mem_ofPred_eq, not_le]
    rfl
  have hd : Disjoint F₀ F₁ := disjoint_left.2 fun y h0 h1 => by
    have := hle (hsub (r' := 3) hl (by norm_num) (by norm_num)) y
    simp only [hF₀, hF₁, mem_ofPred_eq] at h0 h1
    omega
  obtain ⟨ν, hν0, hν1, hνI⟩ := exists_contMDiffMap_zero_one_of_isClosed
    𝓘(ℝ, Fin m → ℂ) (n := (⊤ : ℕ∞)) hF₀c
    ((isOpen_and_isClosed_two_le_countP (d := m) _).2 isClosed_closure) hd
  refine ⟨ν, ν.contMDiff, hνI, fun y hy => hν1 (le_trans hy (hle subset_closure y)),
    fun y hy => hν0 hy, ?_⟩
  set G := {y : SymmetricProductSpace (ModelSurface c) m |
    ¬ 2 ≤ (points y).countP (· ∈ closure (innerSide c c₀ 3))} with hGdef
  have hGo : IsOpen G :=
    ((isOpen_and_isClosed_two_le_countP (d := m) _).2 isClosed_closure).isOpen_compl
  refine eventually_nhdsSet_iff_exists.2 ⟨G, hGo, fun y hy => ?_, fun y hy => hν0 ?_⟩
  · have h1 := hE y hy
    have h2 := hle (hsub (r := 3) (r' := 7 / 2) (by linarith) (by norm_num) (by norm_num)) y
    show ¬ _
    omega
  · have := hle (subset_closure (s := innerSide c c₀ 3)) y
    simp only [hGdef, mem_ofPred_eq] at hy
    show _ ≤ 1
    omega

/-- Scalings of a tamed path towards `i` by a cut-off and a number that moves smoothly from zero
to one vary continuously. -/
theorem continuous_scaledPath_cutoff {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X]
    [IsManifold 𝓘(ℂ, Fin m → ℂ) ω X] {Tα Tβ : Set X}
    {L : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} (hL : Orientation.IsTamedPath Tα Tβ L) {ν : X → ℝ}
    (hν : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℝ) ∞ ν) (hνI : ∀ y, ν y ∈ Icc (0 : ℝ) 1) :
    Continuous (X := ℝ) (Y := EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X) fun τ =>
      Scaling.scaledPath (fun _ y => Real.smoothTransition τ +
        (1 - Real.smoothTransition τ) * ν y) L := by
  refine continuousOn_univ.1 (continuousOn_smoothFamily isOpen_univ fun z a ha => ?_)
  set ρ : ℝ → X → ℝ := fun τ y =>
    Real.smoothTransition τ + (1 - Real.smoothTransition τ) * ν y
  have hρI : ∀ τ y, ρ τ y ∈ Icc (0 : ℝ) 1 := fun τ y => by
    have h1 := Real.smoothTransition.nonneg τ
    have h2 := Real.smoothTransition.le_one τ
    obtain ⟨h3, h4⟩ := hνI y
    constructor <;> simp only [ρ] <;> nlinarith
  have key : ∀ b ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ
        (extChartAt 𝓘(ℝ, Fin m → ℂ) z).target),
      IsUnit (PathCoefficients.coefficients L z b.2 + Scaling.mulI (Fin m → ℂ)) ∧
      IsUnit (1 + ρ b.1 ((extChartAt 𝓘(ℝ, Fin m → ℂ) z).symm b.2.2) •
        Scaling.deviation (PathCoefficients.coefficients L z b.2)) ∧
      PathCoefficients.coefficients (Scaling.scaledPath (fun _ y => ρ b.1 y) L) z b.2 =
        Scaling.scaleToI (ρ b.1 ((extChartAt 𝓘(ℝ, Fin m → ℂ) z).symm b.2.2))
          (PathCoefficients.coefficients L z b.2) := fun b hb => by
    obtain ⟨h1, h2⟩ := hL.isUnit_flatPath hb.2.1 (hρI b.1 _)
      ((extChartAt 𝓘(ℝ, Fin m → ℂ) z).symm b.2.2)
    exact Scaling.coefficients_scaledPath (J := L) (ρ := fun _ y => ρ b.1 y) z (s := b.2.1)
      hb.2.2 h1 h2
  have h1 := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin m → ℂ)) (n := ∞) z
  have h2 := hν.comp_contMDiffOn h1
  have hνc : ContDiffOn ℝ ∞ (fun w : Fin m → ℂ => ν ((extChartAt 𝓘(ℝ, Fin m → ℂ) z).symm w))
      (extChartAt 𝓘(ℝ, Fin m → ℂ) z).target := contMDiffOn_iff_contDiffOn.1 h2
  have hν' : ContDiffWithinAt ℝ ∞ (fun b : ℝ × (ℝ × (Fin m → ℂ)) =>
      ν ((extChartAt 𝓘(ℝ, Fin m → ℂ) z).symm b.2.2))
      ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin m → ℂ) z).target)) a :=
    (hνc a.2.2 ha.2.2).comp
      (g := fun w : Fin m → ℂ => ν ((extChartAt 𝓘(ℝ, Fin m → ℂ) z).symm w)) a
      (f := fun b : ℝ × (ℝ × (Fin m → ℂ)) => b.2.2)
      (contDiff_snd.comp contDiff_snd).contDiffWithinAt fun b hb => hb.2.2
  have hθ' : ContDiffWithinAt ℝ ∞ (fun b : ℝ × (ℝ × (Fin m → ℂ)) => Real.smoothTransition b.1)
      ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin m → ℂ) z).target)) a :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffWithinAt
  exact ((Scaling.contDiffAt_scaleToI (key a ha).1 (key a ha).2.1).comp_contDiffWithinAt a
    (f := fun b : ℝ × (ℝ × (Fin m → ℂ)) =>
      (ρ b.1 ((extChartAt 𝓘(ℝ, Fin m → ℂ) z).symm b.2.2),
        PathCoefficients.coefficients L z b.2))
    ((hθ'.add ((contDiffWithinAt_const.sub hθ').mul hν')).prodMk
      ((PathCoefficients.contDiffOn_coefficients hL.1.2 z a.2 ha.2).comp a contDiffWithinAt_snd
        fun b hb => hb.2))).congr (fun b hb => (key b hb).2.2) (key a ha).2.2

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J} {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- A point of the torus in the disjoint union goes to the model. -/
def sumToModel (D : PointedDiagram) (c : BoundaryCoordinates D.Surface 1) :
    OpenPartialHomeomorph (D.Surface ⊕ AngleTorus) (ModelSurface c) :=
  (sumNew D.Surface).symm.trans (newMap c)

/-- Its value at a point of the torus. -/
theorem sumToModel_inr (e : AngleTorus) : sumToModel D c (Sum.inr e) = newMap c e := by
  show newMap c ((sumNew D.Surface).symm (Sum.inr e)) = _
  have h := (sumNew D.Surface).left_inv (x := e) ((sumNew_spec D.Surface).2.1 ▸ mem_univ e)
  rw [(sumNew_spec D.Surface).1] at h
  rw [h]

/-- It is holomorphic both ways. -/
theorem mdifferentiable_sumToModel : (sumToModel D c).MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := by
  refine OpenPartialHomeomorph.MDifferentiable.trans ?_
    ⟨(contMDiffOn_newMap c).1.mdifferentiableOn (by simp),
      (contMDiffOn_newMap c).2.mdifferentiableOn (by simp)⟩
  exact ⟨(contMDiffOn_sumNew D.Surface).2.mdifferentiableOn (by simp),
    (contMDiffOn_sumNew D.Surface).1.mdifferentiableOn (by simp)⟩

variable (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ) (hG : IsGluedNeckMap S t c Θ)
include hM

/-- The radii of a long neck. -/
theorem neck_radii : 4 * t ^ 20 ≤ 1 ∧ 4 * t ^ 20 ≤ 2 * t ^ 5 ∧ 2 * t ^ 5 < 4 := by
  have h5 : t ^ 5 ≤ 1 := pow_le_one₀ hM.pos.le (by linarith [hM.lt_half])
  have h15 : t ^ 15 ≤ 1 / 8 :=
    (pow_le_pow_of_le_one hM.pos.le (by linarith [hM.lt_half]) (by norm_num : 3 ≤ 15)).trans
      (by nlinarith [pow_le_pow_left₀ hM.pos.le hM.lt_half.le 3])
  have h20 : t ^ 20 = t ^ 5 * t ^ 15 := by rw [← pow_add]
  refine ⟨?_, ?_, by linarith⟩ <;> rw [h20] <;> nlinarith [pow_pos hM.pos 5]

/-- The points of an outer tuple are in the old piece of the model. -/
theorem mem_oldMap_source_of_outer {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ outerTuples (d := D.d) S.coord (t ^ 5)) : ∀ a ∈ points x, a ∈ (oldMap c).source := by
  intro a ha
  obtain ⟨-, h25, h4⟩ := neck_radii hM
  refine hM.shrunk.mem_oldMap_source fun h => ?_
  have := (notMem_disc_iff hM.shrunk.target₀ h4).1 (hx a ha) h.1
  have := h.2
  linarith [hM.shrunk.pos]

include hG

/-- **On the outer tuples `Θ` is gluing**, so at a tuple with a point of the torus near the cross
its derivative carries that of gluing in the disjoint union to that of gluing in the model, the
vector of the torus multiplied by a complex number. -/
theorem exists_pushDeriv_glue {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ outerTuples (d := D.d) S.coord (t ^ 5)) {e : AngleTorus} (he : e ∈ crossNbhd 1) :
    ∃ a : ℂ, (∀ b : ℂ,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (sumToModel D c) (Sum.inr e) b = (a * b : ℂ)) ∧
      ∀ (v : Fin D.d → ℂ) (b : ℂ), pushDeriv Θ (sumTuple x e)
        (mfderiv ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
          (gluePoint (d := D.d) (sumOld D.Surface)) (x, Sum.inr e) ((v, b) : (Fin D.d → ℂ) × ℂ)) =
        (show Fin (D.d + 1) → ℂ from
          mfderiv ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
            (gluePoint (d := D.d) (oldMap c)) (x, newMap c e)
            ((v, a * b) : (Fin D.d → ℂ) × ℂ)) := by
  obtain ⟨-, h25, h4⟩ := neck_radii hM
  have hk : Sum.inr e ∈ (sumToModel D c).source := by
    refine ⟨?_, ?_⟩
    · show Sum.inr e ∈ (sumNew D.Surface).target
      rw [(sumNew_spec D.Surface).2.2]
      exact ⟨e, rfl⟩
    · show (sumNew D.Surface).symm (Sum.inr e) ∈ (newMap c).source
      have h := (sumNew D.Surface).left_inv (x := e) ((sumNew_spec D.Surface).2.1 ▸ mem_univ e)
      rw [(sumNew_spec D.Surface).1] at h
      rw [h]
      exact (mem_newMap_source_crossNbhd hM.shrunk.target he).1
  obtain ⟨a, -, ha⟩ := exists_mfderiv_eq_mul mdifferentiable_sumToModel hk
  refine ⟨a, ha, fun v b => ?_⟩
  set I₂ := (𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ)
  obtain ⟨hs, hs'⟩ := contMDiffOn_sumOld D.Surface
  have hq : (x, Sum.inr e) ∈ piece D.d (sumOld D.Surface) (range Sum.inr) :=
    ⟨fun a _ => mem_sumOld_source a, mem_range_self e⟩
  have hmap : HasMFDerivAt I₂ 𝓘(ℝ, Fin (D.d + 1) → ℂ) (gluePoint (d := D.d) (sumOld D.Surface))
      (x, Sum.inr e) _ :=
        ((contMDiffAt_gluePoint hs hs' hq).mdifferentiableAt (by simp)).hasMFDerivAt
  have hΘ : HasMFDerivAt 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ
      (gluePoint (sumOld D.Surface) (x, Sum.inr e)) (pushDeriv Θ (sumTuple x e)) :=
    ((hM.contMDiffOn.contMDiffAt
      (Θ.open_source.mem_nhds (hG.eq_glue x hx e he).1)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hk' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (sumToModel D c) (Sum.inr e) _ :=
    (((contMDiffOn_real (contMDiffOn_newMap c).1).comp
      ((contMDiffOn_real (contMDiffOn_sumNew D.Surface).2).mono fun q hq => hq.1)
      fun q hq => hq.2).contMDiffAt ((sumToModel D c).open_source.mem_nhds hk)
      |>.mdifferentiableAt (by simp)).hasMFDerivAt
  have hpair : HasMFDerivAt I₂ I₂
      (fun q : SymmetricProductSpace D.Surface D.d × (D.Surface ⊕ AngleTorus) =>
        (q.1, sumToModel D c q.2)) (x, Sum.inr e) _ :=
    (hasMFDerivAt_fst (I := 𝓘(ℝ, Fin D.d → ℂ)) (I' := 𝓘(ℝ, ℂ)) (x, Sum.inr e)).prodMk
      (hk'.comp (x, Sum.inr e)
        (hasMFDerivAt_snd (I := 𝓘(ℝ, Fin D.d → ℂ)) (I' := 𝓘(ℝ, ℂ)) (x, Sum.inr e)))
  have hdW : Disjoint (oldMap c).target (newMap c '' crossNbhd 1) :=
    disjoint_left.2 fun z hz ⟨e', he', hez⟩ =>
      (mem_newMap_source_crossNbhd hM.shrunk.target he').2 (hez ▸ hz)
  have hold : HasMFDerivAt I₂ 𝓘(ℝ, Fin (D.d + 1) → ℂ) (gluePoint (d := D.d) (oldMap c))
      (x, sumToModel D c (Sum.inr e))
      (mfderiv I₂ 𝓘(ℝ, Fin (D.d + 1) → ℂ) (gluePoint (d := D.d) (oldMap c)) (x, newMap c e)) := by
    rw [sumToModel_inr]
    exact ((contMDiffAt_gluePoint (W := newMap c '' crossNbhd 1) (contMDiffOn_oldMap c).1
      (contMDiffOn_oldMap c).2
      (q := (x, newMap c e)) ⟨mem_oldMap_source_of_outer hM hx, e, he, rfl⟩).mdifferentiableAt
        (by simp)).hasMFDerivAt
  have hev : (fun q => Θ (gluePoint (sumOld D.Surface) q)) =ᶠ[𝓝 (x, Sum.inr e)]
      fun q => gluePoint (oldMap c) (q.1, sumToModel D c q.2) := by
    filter_upwards [((isOpen_outerTuples hM.shrunk.target₀ h4).prod
      (IsOpenEmbedding.inr.isOpenMap _ (isOpen_crossNbhd 1))).mem_nhds
        (show (x, Sum.inr e) ∈ _ from ⟨hx, e, he, rfl⟩)] with q hq
    obtain ⟨hq1, e', he', hq2⟩ := hq
    obtain ⟨z, w⟩ := q
    obtain rfl : Sum.inr e' = w := hq2
    rw [sumToModel_inr]
    exact (hG.eq_glue z hq1 e' he').2
  have key := ((hΘ.comp _ hmap).mfderiv).symm.trans
    (hev.mfderiv_eq.trans ((HasMFDerivAt.comp (f := fun q : SymmetricProductSpace D.Surface D.d ×
      (D.Surface ⊕ AngleTorus) => (q.1, sumToModel D c q.2)) (x, Sum.inr e) hold hpair).mfderiv))
  exact (DFunLike.congr_fun key ((v, b) : (Fin D.d → ℂ) × ℂ)).trans
    (congrArg (fun w => mfderiv I₂ 𝓘(ℝ, Fin (D.d + 1) → ℂ) (gluePoint (d := D.d) (oldMap c))
      (x, newMap c e) ((v, w) : (Fin D.d → ℂ) × ℂ)) (ha b))

omit hG

open Classical in
/-- **A cut-off between the tuples with two points inside the unit circle and those with at most
one inside the circle of radius three**, zero near the tori. -/
theorem exists_pairCutoff :
    ∃ ν : SymmetricProductSpace (ModelSurface c) (D.d + 1) → ℝ,
      ContMDiff 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, ℝ) ∞ ν ∧ (∀ y, ν y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, 2 ≤ (points y).countP (· ∈ innerSide c S.coord 1) → ν y = 1) ∧
      (∀ y, (points y).countP (· ∈ innerSide c S.coord 3) ≤ 1 → ν y = 0) ∧
      ∀ᶠ y in 𝓝ˢ (torus (range ∘ (modelDiagram D c hc hdis).lower) ∪
          torus (range ∘ (modelDiagram D c hc hdis).upper)), ν y = 0 := by
  obtain ⟨hl, -, -⟩ := neck_radii hM
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : CompactSpace (ModelSurface c) := (isOfType_modelSurface c D.isOfType).compactSpace
  exact exists_sideCutoff hM.shrunk hl fun y hy =>
    (countP_innerSide_of_mem_torus_model hM.shrunk (S := S) (ρ := 7 / 2) (by linarith) hy).le

include hG

omit hM hG in
/-- Where a point of a tuple is in the disc of the point of stabilisation the path is `i`. -/
theorem modelMap_eq_mulI {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x : SymmetricProductSpace D.Surface D.d}
    (h : ∃ a ∈ points x, a ∈ (S.coord.coord 0).source) :
    Scaling.modelMap (J s x) = Scaling.mulI (Fin D.d → ℂ) :=
  ContinuousLinearMap.ext (S.good.1.2.1 s hs x (S.mem_nearDiagonal x h))

omit hG in
/-- Off the outer tuples a scaling of the path of the diagram changes nothing. -/
theorem intertwines_scaled_inner {θ : ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∉ outerTuples (d := D.d) S.coord (t ^ 5)) {e : AngleTorus}
    (hy : sumTuple x e ∈ Θ.source) (v : Fin (D.d + 1) → ℂ) :
    mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ (sumTuple x e)
        (sumPath (Scaling.scaledPath (fun _ _ => θ) J) s (sumTuple x e) v) =
      Scaling.scaleToI 1 (Scaling.modelMap (J' s (Θ (sumTuple x e))))
        (mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ (sumTuple x e) v) := by
  classical
  obtain ⟨-, -, h4⟩ := neck_radii hM
  have hJI := modelMap_eq_mulI (S := S) (x := x) hs
  set L := Scaling.scaledPath (fun _ _ => θ) J
  have hsrc : ∃ a ∈ points x, a ∈ (S.coord.coord 0).source := by
    simp only [outerTuples, mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨a, ha, w, hw, rfl⟩ := hx
    exact ⟨_, ha, (S.coord.coord 0).map_target
      (hM.shrunk.target₀ ▸ closedBall_subset_ball h4 hw)⟩
  have hsame : sumPath L s (sumTuple x e) = sumPath J s (sumTuple x e) := by
    have hmem : (x, Sum.inr e) ∈ (splitChart (d := D.d) (sumOld D.Surface)
        (isOpen_range_sumInr D.Surface) (disjoint_sumOld D.Surface)).source :=
      (mem_splitChart_source _ _ _).2 ⟨fun a _ => mem_sumOld_source a, mem_range_self e⟩
    have hinv := (splitChart (d := D.d) (sumOld D.Surface) (isOpen_range_sumInr D.Surface)
      (disjoint_sumOld D.Surface)).left_inv hmem
    have hLJ : Scaling.modelMap (L s x) = Scaling.modelMap (J s x) := by
      show Scaling.scaleToI (θ) (Scaling.modelMap (J s x)) = _
      rw [hJI hsrc, Scaling.scaleToI_mulI]
    show splitMap (sumOld D.Surface) (isOpen_range_sumInr D.Surface) (disjoint_sumOld D.Surface)
        (fun _ => 1) L s (sumTuple x e) =
      splitMap (sumOld D.Surface) (isOpen_range_sumInr D.Surface) (disjoint_sumOld D.Surface)
        (fun _ => 1) J s (sumTuple x e)
    have hy' : sumTuple x e ∈ (splitChart (d := D.d) (sumOld D.Surface)
        (isOpen_range_sumInr D.Surface) (disjoint_sumOld D.Surface)).target :=
      (splitChart (d := D.d) (sumOld D.Surface) (isOpen_range_sumInr D.Surface)
        (disjoint_sumOld D.Surface)).map_source hmem
    have hinv' : (splitChart (d := D.d) (sumOld D.Surface) (isOpen_range_sumInr D.Surface)
        (disjoint_sumOld D.Surface)).symm (sumTuple x e) = (x, Sum.inr e) := hinv
    unfold splitMap
    rw [if_pos hy', if_pos hy', hinv']
    dsimp only
    rw [hLJ]
  rw [hsame, hM.intertwines s hs _ hy v]
  exact (DFunLike.congr_fun (scaleToI_one_of_isPath hM.isPath hs (Θ (sumTuple x e)))
    (mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ (sumTuple x e) v)).symm

/-- On the outer tuples scaling the path of the model by `r` scales that of the diagram by any
number that agrees with `r` where the latter path is not `i`. -/
theorem intertwines_scaled_outer {θ r : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hrI : r ∈ Icc (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ outerTuples (d := D.d) S.coord (t ^ 5)) {e : AngleTorus} (he : e ∈ crossNbhd 1)
    (hr : r = θ ∨ ∃ a ∈ points x, a ∈ (S.coord.coord 0).source) (v : Fin (D.d + 1) → ℂ) :
    mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ (sumTuple x e)
        (sumPath (Scaling.scaledPath (fun _ _ => θ) J) s (sumTuple x e) v) =
      Scaling.scaleToI r (Scaling.modelMap (J' s (Θ (sumTuple x e))))
        (mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ (sumTuple x e) v) := by
  classical
  have hJI := modelMap_eq_mulI (S := S) (x := x) hs
  have hy := (hG.eq_glue x hx e he).1
  have hJ := S.good.1
  have hT := isTamedPath_of_isPath hJ
  set L := Scaling.scaledPath (fun _ _ => θ) J
  have hL : A.IsPath L := A.toNearlySymmetricData.isPath_scaledPath hJ hθ
  set I₂ := (𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ)
  obtain ⟨hso, hso'⟩ := contMDiffOn_sumOld D.Surface
  have hq : (x, Sum.inr e) ∈ piece D.d (sumOld D.Surface) (range Sum.inr) :=
    ⟨fun a _ => mem_sumOld_source a, mem_range_self e⟩
  set T₀ : ((Fin D.d → ℂ) × ℂ) →L[ℝ] (Fin (D.d + 1) → ℂ) :=
    mfderiv I₂ 𝓘(ℝ, Fin (D.d + 1) → ℂ) (gluePoint (d := D.d) (sumOld D.Surface)) (x, Sum.inr e)
  set T : ((Fin D.d → ℂ) × ℂ) →L[ℝ] (Fin (D.d + 1) → ℂ) :=
    (pushDeriv Θ (sumTuple x e)).comp T₀
  have hd : Θ.MDifferentiable 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) :=
    ⟨hM.contMDiffOn.mdifferentiableOn (by simp), hM.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have hT₀ := bijective_mfderiv_gluePoint hso hso' (disjoint_sumOld D.Surface) hq
  have hTb : Function.Bijective T := (hd.mfderiv_bijective hy).comp hT₀
  obtain ⟨a, -, ha⟩ := exists_pushDeriv_glue hM hG hx he
  have hTI : ∀ (u : Fin D.d → ℂ) (b : ℂ),
      T (Complex.I • u, Complex.I * b) = Complex.I • T (u, b) := fun u b => by
    show pushDeriv Θ _ (T₀ _) = Complex.I • pushDeriv Θ _ (T₀ _)
    refine (ha _ _).trans (Eq.trans ?_ (congrArg (Complex.I • ·) (ha u b).symm))
    rw [mul_left_comm]
    exact mfderiv_gluePoint_smul_I (W := newMap c '' crossNbhd 1) (contMDiffOn_oldMap c).1
      (contMDiffOn_oldMap c).2 ⟨mem_oldMap_source_of_outer hM hx, e, he, rfl⟩ u (a * b)
  have hsum : ∀ {L' : MinusContinuation.DiagramPath D}, A.IsPath L' →
      ∀ (u : Fin D.d → ℂ) (b : ℂ), sumPath L' s (sumTuple x e) (T₀ (u, b)) =
        T₀ (L' s x u, Complex.I * b) := fun {L'} hL' u b =>
    (isSplit_sumPath (J := L') (W := range Sum.inr) Subset.rfl s hs _ hq u b).trans
      (congrArg (fun w : Fin D.d → ℂ => T₀ (w, Complex.I * b))
        (DFunLike.congr_fun (scaleToI_one_of_isPath hL' hs x) u))
  have hB : ∀ (u : Fin D.d → ℂ) (b : ℂ), Scaling.modelMap (J' s (Θ (sumTuple x e))) (T (u, b)) =
      T (Scaling.modelMap (J s x) u, Complex.I * b) := fun u b =>
    (hM.intertwines s hs _ hy (T₀ (u, b))).symm.trans
      (congrArg (pushDeriv Θ (sumTuple x e)) (hsum hJ u b))
  obtain ⟨⟨u, b⟩, rfl⟩ := hT₀.2 v
  obtain ⟨hu, hu'⟩ := hT.isUnit_flatPath hs hrI x
  refine (congrArg (pushDeriv Θ (sumTuple x e)) (hsum hL u b)).trans ?_
  refine Eq.trans ?_ (scaleToI_pair (E := Fin D.d → ℂ) (F := Fin (D.d + 1) → ℂ) (T := T)
    (B := Scaling.modelMap (show TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) (Θ (sumTuple x e)) →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) (Θ (sumTuple x e)) from J' s (Θ (sumTuple x e))))
    (K := Scaling.modelMap (J s x)) hTb hTI hB
    hu hu' u b).symm
  show T (L s x u, Complex.I * b) = _
  refine congrArg (fun w : Fin D.d → ℂ => T (w, Complex.I * b)) ?_
  show Scaling.scaleToI (θ) (Scaling.modelMap (J s x)) u = _
  rcases hr with hr | hr
  · rw [hr]
  · rw [hJI hr, Scaling.scaleToI_mulI, Scaling.scaleToI_mulI]

open Classical in
/-- **The scalings are carried**: scaling the path of the model by a cut-off between the two sets
and a number scales the path of the diagram by that number. -/
theorem intertwines_scaledPath {ν : SymmetricProductSpace (ModelSurface c) (D.d + 1) → ℝ}
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hνI : ∀ y, ν y ∈ Icc (0 : ℝ) 1)
    (hν1 : ∀ y, 2 ≤ (points y).countP (· ∈ innerSide c S.coord 1) → ν y = 1)
    (hν0 : ∀ y, (points y).countP (· ∈ innerSide c S.coord 3) ≤ 1 → ν y = 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1)} (hy : y ∈ Θ.source)
    (v : Fin (D.d + 1) → ℂ) :
    mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ y
        (sumPath (Scaling.scaledPath (fun _ _ => θ) J) s y v) =
      Scaling.scaledPath (fun _ z => θ + (1 - θ) * ν z)
        (show EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
          (SymmetricProductSpace (ModelSurface c) (D.d + 1))
          from J') s (Θ y)
        (mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ y v) := by
  obtain ⟨x, e, he, rfl⟩ := hM.source_subset y hy
  show _ = Scaling.scaleToI (θ + (1 - θ) * ν (Θ (sumTuple x e)))
    (Scaling.modelMap (show TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) (Θ (sumTuple x e)) →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) (Θ (sumTuple x e)) from J' s (Θ (sumTuple x e)))) _
  by_cases hx : x ∈ outerTuples (d := D.d) S.coord (t ^ 5)
  swap
  · rw [hν1 _ (hG.two_le_countP x hx e hy), mul_one, add_sub_cancel]
    exact intertwines_scaled_inner hM hs hx hy v
  obtain ⟨hl, -, -⟩ := neck_radii hM
  obtain ⟨h1, h2⟩ := hθ
  obtain ⟨h3, h4⟩ := hνI (Θ (sumTuple x e))
  refine intertwines_scaled_outer hM hG ⟨h1, h2⟩ ⟨by nlinarith, by nlinarith⟩ hs hx he ?_ v
  by_cases hsrc : ∃ p ∈ points x, p ∈ (S.coord.coord 0).source
  · exact Or.inr hsrc
  refine Or.inl ?_
  rw [hν0 _ ?_, mul_zero, add_zero]
  rw [(hG.eq_glue x hx e he).2, points_gluePoint, Multiset.countP_cons]
  have h0 : ((points x).map (oldMap c)).countP (· ∈ innerSide c S.coord 3) = 0 := by
    rw [Multiset.countP_eq_zero]
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hz
    exact fun h => hsrc ⟨p, hp, ((hM.shrunk.oldMap_mem_innerSide_iff (by linarith)
      (mem_oldMap_source_of_outer hM hx p hp)).1 h).1⟩
  rw [h0]
  split_ifs <;> omega

/-- **The homotopy along the scalings**: paths of the model from `i` near the tori to its path,
carried by `Θ` from the scalings of the path of the diagram. -/
theorem exists_neckHomotopy :
    ∃ P : ℝ → MinusContinuation.DiagramPath (modelDiagram D c hc hdis),
      (∀ τ ∈ Icc (0 : ℝ) 1, A'.IsPath (P τ)) ∧
      Continuous (X := ℝ) (Y := EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (SymmetricProductSpace (ModelSurface c) (D.d + 1))) P ∧
      P 1 = Scaling.scaledPath (fun _ _ => 1) J' ∧
      (∀ᶠ y in 𝓝ˢ (torus (range ∘ (modelDiagram D c hc hdis).lower) ∪
          torus (range ∘ (modelDiagram D c hc hdis).upper)),
        ∀ (s : ℝ) (v : Fin (D.d + 1) → ℂ), P 0 s y v = Complex.I • v) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Θ.source, ∀ v : Fin (D.d + 1) → ℂ,
        mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ y
            (sumPath (Scaling.scaledPath (fun _ _ => Real.smoothTransition τ) J) s y v) =
          P τ s (Θ y) (mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ y v) := by
  classical
  obtain ⟨ν, hν, hνI, hν1, hν0, hνtori⟩ := exists_pairCutoff hM
  obtain ⟨hl, h25, h4⟩ := neck_radii hM
  set θ := Real.smoothTransition
  have hθ : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  set ρ : ℝ → SymmetricProductSpace (ModelSurface c) (D.d + 1) → ℝ :=
    fun τ y => θ τ + (1 - θ τ) * ν y with hρ
  have hρI : ∀ τ y, ρ τ y ∈ Icc (0 : ℝ) 1 := fun τ y => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hθ τ, hνI y
    constructor <;> simp only [hρ] <;> nlinarith
  set P : ℝ → MinusContinuation.DiagramPath (modelDiagram D c hc hdis) :=
    fun τ => Scaling.scaledPath (fun _ y => ρ τ y)
      (show EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (SymmetricProductSpace (ModelSurface c) (D.d + 1))
        from J') with hP
  have hJ' := hM.isPath
  have hT' := isTamedPath_of_isPath hJ'
  have hJ := S.good.1
  have hT := isTamedPath_of_isPath hJ
  refine ⟨P, fun τ _ => ?_, ?_, ?_, ?_, fun τ _ s hs y hy v => ?_⟩
  · refine Scaling.isNearlySymmetricPathFor_scaledPath A'.toNearlySymmetricData.diagonal_subset
      A'.toNearlySymmetricData.metric_mul_I hJ' ?_ fun s _ y => hρI τ y
    exact (contMDiff_const.add ((contMDiff_const.mul hν).comp contMDiff_snd)).contMDiffOn
  · exact continuous_scaledPath_cutoff
      (L := (show EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (SymmetricProductSpace (ModelSurface c) (D.d + 1)) from J'))
      hT' hν hνI
  · simp only [hP, hρ, show θ 1 = 1 from Real.smoothTransition.one, sub_self, zero_mul, add_zero]

  · filter_upwards [hνtori] with y (hy : ν y = 0) s v
    show Scaling.scaleToI (ρ 0 y) (Scaling.modelMap (J' s y)) v = _
    rw [hρ]
    simp only [show θ 0 = 0 from Real.smoothTransition.zero, hy, mul_zero, add_zero,
      Scaling.scaleToI_zero]
    rfl
  exact intertwines_scaledPath hM hG (hθ τ) (hνI) hν1 hν0 hs hy v

end HeegaardFloer.NeckSigns

end
