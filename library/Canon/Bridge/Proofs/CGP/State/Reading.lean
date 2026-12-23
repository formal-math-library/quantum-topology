/-
Decorated cobordisms of the other part of the library that read those of this library.
-/
import Canon.Bridge.Proofs.CGP.Graph.SquareInverse
import Canon.Bridge.Proofs.CGP.Graph.Strands
import Canon.Bridge.Proofs.CGP.GraphLabelling
import Canon.Bridge.Proofs.CGP.SlicedValue
import Canon.Bridge.Proofs.CGP.State.Cylinder.Reading
import Canon.Bridge.Proofs.CGP.State.FramedCores
import Canon.Bridge.Proofs.CGP.State.Realises
import Canon.Lemmas.CGP.GraphCollar

/-!
# Readings of decorated cobordisms

A decorated cobordism of the other part of the library reads one of this library when it has its bordism,
weight, class and points, when each band inside is on the side of the drawn normal in some oriented
chart, and when its coupons are the squares of the figure after changes of parameter along
horizontal lines, labelled by the arrows of these squares.

## Main definitions

* `CGP.BandAt o x T v ν`: `v` represents the normal `ν` of velocity `T` at the point `x`.
* `CGP.CobordismGraph.IsStrandFollowedBy T G J`: the strands of `G` follow those of `T`.
* `CGP.CobordismGraph.IsFollowedBy T G J`: the graph `G` follows the graph `T` through `J`.
* `CGP.DecoratedCobordism.IsReading M W J`: `W` reads `M` through `J`.

## Main results

* `CGP.BandAt.image`, `CGP.BandAt.linearIndependent_segment`;
* `CGP.IsLevelChange.exists_comp_inverse`;
* `CGP.CobordismGraph.figure_fst_eq`: the points of a figure over one point.
-/

open scoped Manifold ContDiff
open Set Function QuantumGroup UnrolledSl2
open RibbonGraphB (det3 outward)

noncomputable section

namespace CGP

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]

/-- In an oriented chart at `x` the vector `v` is on the side of the normal `ν` of velocity `T`. -/
def BandAt (o : Manifold.Orientation I W) (x : W) (T v ν : E) : Prop :=
  ∃ (φ : ℝ × ℝ × ℝ → W) (q T₀ v₀ ν₀ : ℝ × ℝ × ℝ), φ q = x ∧
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I φ q ∧
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      o φ q ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I φ q T₀ : E) = T ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I φ q v₀ : E) = v ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I φ q ν₀ : E) = ν ∧ InCone T₀ v₀ ν₀

namespace BandAt

variable {o : Manifold.Orientation I W} {x : W} {T v v' ν : E}

/-- A map that preserves the orientation takes representatives to representatives. -/
theorem image (h : BandAt o x T v ν) {W' : Type*} [TopologicalSpace W'] [ChartedSpace H W']
    [IsManifold I 1 W'] {o' : Manifold.Orientation I W'} {g : W → W'}
    (hg : MDifferentiableAt I I g x) (ho : o.PreservesAt o' g x) :
    BandAt o' (g x) (mfderiv I I g x T) (mfderiv I I g x v) (mfderiv I I g x ν) := by
  obtain ⟨φ, q, T₀, v₀, ν₀, rfl, hφ, hφo, rfl, rfl, rfl, hc⟩ := h
  refine ⟨g ∘ φ, q, T₀, v₀, ν₀, rfl, hg.comp q hφ, ho.comp hφo hg hφ, ?_, ?_, ?_, hc⟩ <;>
  · rw [mfderiv_comp q hg hφ]
    rfl

/-- Representatives depend on the direction of the velocity and the class of the normal. -/
theorem change (h : BandAt o x T v ν) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    BandAt o x (a • T) v (b • ν + c • T) := by
  obtain ⟨φ, q, T₀, v₀, ν₀, rfl, hφ, hφo, rfl, rfl, rfl, hc⟩ := h
  refine ⟨φ, q, a • T₀, v₀, b • ν₀ + c • T₀, rfl, hφ, hφo, ?_, rfl, ?_, hc.change ha hb c⟩
  · exact map_smul _ _ _
  · exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))

/-- The segment between two representatives avoids the line of the velocity. -/
theorem linearIndependent_segment (h : BandAt o x T v ν) (h' : BandAt o x T v' ν)
    (hi : LinearIndependent ℝ ![T, ν]) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![T, (1 - u) • v + u • v'] := by
  obtain ⟨φ, q, T₁, v₁, ν₁, rfl, -, hφ, rfl, rfl, rfl, hc⟩ := h
  obtain ⟨ψ, p, T₂, v₂, ν₂, hp, -, hψ, hT, rfl, hν, hc'⟩ := h'
  obtain ⟨A, hA, hAd⟩ := exists_positive_change hφ hψ hp.symm
  obtain ⟨L, hL, -⟩ := hψ
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p) := fun a b e =>
    L.injective ((hL a).trans (e.trans (hL b).symm))
  have hT' : A T₁ = T₂ := hinj ((hAd T₁).trans hT.symm)
  have hν' : A ν₁ = ν₂ := hinj ((hAd ν₁).trans hν.symm)
  let D : (ℝ × ℝ × ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p
  have hD : Injective D := hinj
  have hAD : ∀ w, D (A w) = (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I φ q w : E) := hAd
  have hcA : InCone T₂ (A v₁) ν₂ := by
    have := hc.map A hA
    rwa [hT', hν'] at this
  have hi₂ : LinearIndependent ℝ ![T₂, ν₂] := by
    refine LinearIndependent.pair_iff.2 fun a b e => LinearIndependent.pair_iff.1 hi a b ?_
    have e' := congrArg D e
    rw [map_add, map_smul, map_smul, map_zero, ← hT', ← hν', hAD, hAD] at e'
    exact e'
  refine LinearIndependent.pair_iff.2 fun a b e =>
    LinearIndependent.pair_iff.1 (hcA.linearIndependent_segment hc' hi₂ hu) a b (hD ?_)
  rw [map_zero, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hAD v₁, ← hT', hAD T₁]
  exact e

end BandAt

end Band

namespace IsLevelChange

/-- Two changes of parameter along horizontal lines differ by a third. -/
theorem exists_comp_inverse {ρ ρ' : ℝ × ℝ → ℝ × ℝ} (h : IsLevelChange ρ)
    (h' : IsLevelChange ρ') :
    ∃ σ, IsLevelChange σ ∧ ∀ q ∈ Icc (0 : ℝ × ℝ) 1, ρ' (σ q) = ρ q := by
  have hu : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, UniqueDiffWithinAt ℝ (Icc (0 : ℝ × ℝ) 1) q := by
    rw [← Icc_prod_Icc]
    exact (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  have hd : ∀ {f : ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ f → ∀ q, DifferentiableAt ℝ f q :=
    fun hf q => hf.differentiable (by simp) q
  have hsnd : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, ∀ v : ℝ × ℝ, (fderiv ℝ ρ' q v).2 = v.2 := fun q hq v => by
    have e : fderivWithin ℝ (fun p => (ρ' p).2) (Icc 0 1) q =
        fderivWithin ℝ Prod.snd (Icc 0 1) q :=
      fderivWithin_congr h'.level (h'.level q hq)
    rw [DifferentiableAt.fderivWithin (f := fun p => (ρ' p).2) (hd h'.contDiff q).snd (hu q hq),
      fderivWithin_snd (hu q hq), fderiv.snd (hd h'.contDiff q)] at e
    exact DFunLike.congr_fun e v
  have hinj : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, Injective (fderiv ℝ ρ' q) := fun q hq => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h2 : v.2 = 0 := by rw [← hsnd q hq v, hv]; rfl
    rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) from Prod.ext (by simp) (by simp [h2]), map_smul] at hv
    have h1 : v.1 = 0 := by
      have e := congrArg Prod.fst hv
      rw [Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at e
      exact (mul_eq_zero.1 e).resolve_right (h'.pos q hq).ne'
    exact Prod.ext h1 h2
  obtain ⟨k, hk, hkρ⟩ := RibbonGraphB.exists_leftInverse_of_isCompact rfl h'.contDiff isCompact_Icc
    h'.bijOn.injOn hinj
  have hσ : ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      k (ρ q) ∈ Icc (0 : ℝ × ℝ) 1 ∧ ρ' (k (ρ q)) = ρ q := fun q hq => by
    obtain ⟨p, hp, e⟩ := h'.bijOn.surjOn (h.bijOn.mapsTo hq)
    rw [← e, hkρ p hp]
    exact ⟨hp, rfl⟩
  refine ⟨k ∘ ρ, ⟨hk.comp h.contDiff, ⟨fun q hq => (hσ q hq).1, fun a ha b hb e => ?_,
    fun p hp => ?_⟩, fun q hq => ?_, fun q hq hs => ?_, fun q hq => ?_⟩, fun q hq => (hσ q hq).2⟩
  · refine h.bijOn.injOn ha hb ?_
    rw [← (hσ a ha).2, ← (hσ b hb).2, show k (ρ a) = k (ρ b) from e]
  · obtain ⟨a, ha, e⟩ := h.bijOn.surjOn (h'.bijOn.mapsTo hp)
    exact ⟨a, ha, (congrArg k e).trans (hkρ p hp)⟩
  · exact (h'.level _ (hσ q hq).1).symm.trans ((congrArg Prod.snd (hσ q hq).2).trans
      (h.level q hq))
  · show k (ρ q) = q
    rw [h.side q hq hs]
    exact (congrArg k (h'.side q hq hs).symm).trans (hkρ q hq)
  · obtain ⟨p, hp, e⟩ : ∃ p ∈ Icc (0 : ℝ × ℝ) 1, ρ' p = ρ q :=
      ⟨_, (hσ q hq).1, (hσ q hq).2⟩
    have hk₁ : fderiv ℝ k (ρ' p) (fderiv ℝ ρ' p (1, 0)) = (1, 0) := by
      have e₁ : fderivWithin ℝ (k ∘ ρ') (Icc 0 1) p = fderivWithin ℝ id (Icc 0 1) p :=
        fderivWithin_congr hkρ (hkρ p hp)
      rw [DifferentiableAt.fderivWithin ((hd hk _).comp p (hd h'.contDiff p)) (hu p hp),
        fderivWithin_id (hu p hp), fderiv_comp p (hd hk _) (hd h'.contDiff p)] at e₁
      exact DFunLike.congr_fun e₁ (1, 0)
    rw [h'.fderiv_horizontal hp,
      show ((fderiv ℝ ρ' p (1, 0)).1, (0 : ℝ)) = (fderiv ℝ ρ' p (1, 0)).1 • ((1 : ℝ), (0 : ℝ)) by
        simp, map_smul] at hk₁
    have hk₂ : 0 < (fderiv ℝ k (ρ' p) (1, 0)).1 := by
      have e₁ := congrArg Prod.fst hk₁
      rw [Prod.smul_fst, smul_eq_mul] at e₁
      exact pos_of_mul_pos_right (e₁ ▸ one_pos) (h'.pos p hp).le
    rw [fderiv_comp q (hd hk _) (hd h.contDiff q), ContinuousLinearMap.comp_apply,
      h.fderiv_horizontal hq, show ((fderiv ℝ ρ q (1, 0)).1, (0 : ℝ)) =
        (fderiv ℝ ρ q (1, 0)).1 • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, Prod.smul_fst, ← e]
    exact mul_pos (h.pos q hq) hk₂

end IsLevelChange

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

namespace CobordismGraph

variable {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)

/-- A point of a figure in the drawing. -/
theorem exists_of_mem_figure_fst
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r} (hz : z ∈ T.figure.1) :
    ∃ h ρ, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      T.diagram.strand ρ s ∈ T.nhd ∧
      z = ⟨T.chart h (T.diagram.strand ρ s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
          ((a * outward (T.diagram.graph.dir ρ)) • deriv (T.diagram.strand ρ) s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
          (b • T.diagram.framing ρ s + c • deriv (T.diagram.strand ρ) s),
        T.diagram.colouring.ribbon ρ⟩ := by
  have hfig1 : T.figure.1 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ RibbonGraphB.openCube}, T.diagram.figure.2)).1 := by
    show (⨆ h, ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ RibbonGraphB.openCube}, T.diagram.figure.2)).1 = _
    rw [Prod.fst_iSup, Set.iSup_eq_iUnion]
  rw [hfig1, mem_iUnion] at hz
  obtain ⟨h, z₀, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hcube⟩, rfl⟩ := hz
  exact ⟨h, ρ, s, hs, a, ha, b, hb, c,
    T.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hcube⟩, rfl⟩

/-- The velocity and the normal of a point of a figure are independent. -/
theorem linearIndependent_of_mem_figure
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r} (hz : z ∈ T.figure.1) :
    LinearIndependent ℝ ![(show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.1),
      (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.2.1)] := by
  obtain ⟨h, ρ, s, hs, a, ha, b, hb, c, hN, rfl⟩ := T.exists_of_mem_figure_fst hz
  let D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
  have hD : Injective D := (T.bijective_mfderiv_chart h hN).injective
  refine LinearIndependent.pair_iff.2 fun x y e => ?_
  change x • D _ + y • D _ = 0 at e
  rw [← map_smul, ← map_smul, ← map_add] at e
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (T.diagram.framing_independent ρ s hs)
    (x * (a * outward (T.diagram.graph.dir ρ)) + y * c) (y * b) (by
      refine Eq.trans ?_ (hD (e.trans (map_zero D).symm))
      module)
  have hy : y = 0 := (mul_eq_zero.1 h2).resolve_right hb.ne'
  rw [hy, zero_mul, add_zero, mul_eq_zero, mul_eq_zero] at h1
  have ho : outward (T.diagram.graph.dir ρ) ≠ 0 := by
    cases T.diagram.graph.dir ρ <;> simp [outward]
  exact ⟨h1.resolve_right fun h => h.elim ha.ne' ho, hy⟩

/-- Two points of a figure at one place differ as the points of one drawn ribbon. -/
theorem figure_fst_eq
    {z z' : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r} (hz : z ∈ T.figure.1) (hz' : z' ∈ T.figure.1) (e : z.1 = z'.1) :
    z'.2.2.2 = z.2.2.2 ∧ ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
      (z'.2.1 : EuclideanSpace ℝ (Fin (2 + 1))) =
        a • (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.1) ∧
      (z'.2.2.1 : EuclideanSpace ℝ (Fin (2 + 1))) =
        b • (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.2.1) +
          c • (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.1) := by
  obtain ⟨h, ρ, s, hs, a, ha, b, hb, c, hN, rfl⟩ := T.exists_of_mem_figure_fst hz
  obtain ⟨h', ρ', s', hs', a', ha', b', hb', c', hN', rfl⟩ := T.exists_of_mem_figure_fst hz'
  have e₀ : T.diagram.strand ρ s = T.diagram.strand ρ' s' := T.injOn_chart h hN hN' e
  obtain ⟨rfl, hper⟩ := T.diagram.eq_apply_of_strand_eq (Or.inr hs) (Or.inr hs') e₀
  have e₁ := hper (deriv (T.diagram.strand ρ)) fun hr t => by
    rw [← deriv_comp_add_const (f := T.diagram.strand ρ) (a := (1 : ℝ))]
    exact congrFun (congrArg deriv (funext (T.diagram.annular_periodic ρ hr).1)) t
  have e₂ := hper (T.diagram.framing ρ) fun hr => (T.diagram.annular_periodic ρ hr).2
  let D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
  have ho : outward (T.diagram.graph.dir ρ) ≠ 0 := by
    cases T.diagram.graph.dir ρ <;> simp [outward]
  refine ⟨rfl, a' / a, b' / b,
    (c' - b' / b * c) / (a * outward (T.diagram.graph.dir ρ)), div_pos ha' ha, div_pos hb' hb, ?_,
    ?_⟩
  · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s') _ = _
    rw [← e₁, ← e₀]
    show D _ = (a' / a) • D _
    rw [← map_smul, smul_smul]
    congr 2
    field_simp
  · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s') _ = _
    rw [← e₁, ← e₂, ← e₀]
    show D _ = (b' / b) • D _ + _ • D _
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    match_scalars <;> field_simp
    ring

end CobordismGraph

attribute [local instance] Bridge.weightRibbon

section Followed

variable [r.AtLeastTwo]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y]
  [IsManifold (Canon.collarModel 2) ∞ Y]

/-- The strands of `G` follow those of `T` through `J`: off the free ends they are the ribbons of
the figure of `T`, with bands on the side of the drawn normals. -/
structure CobordismGraph.IsStrandFollowedBy {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W)
    (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y)
    (J : W.carrier → Y) : Prop where
  strand : ∀ e, ∀ t ∈ G.domain e,
    (∃ i, ∃ b : Fin 2, ∃ k, e = Sum.inr i ∧ t = ((b : ℕ) : ℝ) ∧
      G.endpoint (i, b) = Sum.inr k) ∨
    ∃ z ∈ T.figure.1, ∃ (w : EuclideanSpace ℝ (Fin (2 + 1))) (a : ℝ), 0 < a ∧
      G.curve e t = J z.1 ∧ G.strandColour e = Bridge.toOtherObj z.2.2.2 ∧
      (G.velocity e t : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        a • (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J z.1 z.2.1) ∧
      ((G.band e t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J z.1 w ∧
      BandAt W.orientation z.1 (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.1) w
        (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.2.1)
  strand_surj : ∀ z ∈ T.figure.1, ∃ e, ∃ t ∈ G.domain e, G.curve e t = J z.1

/-- The graph `G` of the other part of the library follows the graph `T` through `J`: off its free ends its
strands are the ribbons of the figure of `T` with bands on the side of the drawn normals, and its
coupons are the squares of the figure, up to changes of parameter along horizontal lines, with
labels given by their arrows. -/
structure CobordismGraph.IsFollowedBy {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W)
    (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y)
    (J : W.carrier → Y) : Prop extends CobordismGraph.IsStrandFollowedBy T G J where
  coupon : ∀ c, ∃ w ∈ T.figure.2,
    (∃ ρ, IsLevelChange ρ ∧ ∀ q ∈ Icc (0 : ℝ × ℝ) 1, ∀ hq : ρ q ∈ RibbonGraphB.unitSquare,
      G.coupon c q = J (w.1 ⟨ρ q, hq⟩)) ∧
    ∃ (s t : List (Canon.TangleEnd (WeightModuleB r)))
      (hX : w.2.left = RibbonGraphB.tensorList (s.map (Canon.endObject id)))
      (hY : w.2.right = RibbonGraphB.tensorList (t.map (Canon.endObject id))),
      G.label c = (Bridge.transfer r).boxLabel s t hX hY w.2.hom
  coupon_surj : ∀ w ∈ T.figure.2, ∃ c, G.coupon c '' Icc (0 : ℝ × ℝ) 1 = J '' range w.1

end Followed

namespace DecoratedCobordism

variable [r.AtLeastTwo]

/-- `W` reads `M` through `J`: the data of a plain reading, and the graph of `W` follows that of
`M`. -/
structure IsReading (M : DecoratedCobordism S S')
    (W : Canon.DecoratedCobordism S.toOther S'.toOther)
    (J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier) : Prop
    extends IsPlainReading M W J, CobordismGraph.IsFollowedBy M.graph W.graph J

end DecoratedCobordism

end CGP

end
