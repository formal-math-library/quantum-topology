/-
An isotopy of one family of circles in normal position over a region.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Lowered
import Canon.Bridge.Proofs.Sutured.Nice.Swept.MoveField
import Canon.Bridge.Proofs.Sutured.Nice.Swept.PushDiagram

/-!
# Isotopies that keep normal position

An isotopy of the upper circles of a diagram with compact support off the first edges of a region,
or of the lower ones with support off the second edges, is carried out by the field with a
decomposing surface kept in normal position over the region: the surface is first moved, along the
field and fixing the boundary, to the other side of the part where the field will change.

## Main results

* `Sutured.Nice.exists_isotoped_adapted`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- The edges that the support of an isotopy of the family `c` avoids. -/
@[reducible]
def avoidedEdge (C : SurfaceCut D.Surface) (c : Bool) : Set D.Surface :=
  bif c then C.edgeA else C.edgeB

/-- The circles of the family `c`. -/
@[reducible]
def family (D : BalancedDiagram γ) (c : Bool) : Fin D.size → Circle → D.Surface :=
  bif c then D.upper else D.lower

/-- A diffeomorphism fixed off a set takes circles that miss an edge off it to circles that miss
it. -/
theorem disjoint_range_comp_of_fixed {X : Type*} {g : X → X} (hg : Injective g) {L A : Set X}
    (hfix : ∀ y ∉ L, g y = y) (hLA : Disjoint L A) {c : Circle → X}
    (hc : Disjoint (range c) A) : Disjoint (range (g ∘ c)) A := by
  rw [disjoint_left]
  rintro _ ⟨t, rfl⟩ hA
  exact disjoint_left.1 hc ⟨t, rfl⟩
    (hg (hfix _ (fun h => disjoint_left.1 hLA h hA)) ▸ hA : c t ∈ A)

/-- **An isotopy that keeps normal position.**  An isotopy of one family of circles with compact
support off the avoided edges of that family, after which the circles still cross, is carried out
by a change of the field, with the surface moved by an isotopy that fixes the boundary. -/
theorem exists_isotoped_adapted (ha : D.IsAdaptedTo C S) (c : Bool) {L : Set D.Surface}
    (hL : IsCompact L) (hLE : Disjoint L (avoidedEdge C c))
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ)
    (hcr : if c then HeegaardFloer.CurveFamily.Crosses D.lower (fun j => Φ.map 1 ∘ D.upper j)
      else HeegaardFloer.CurveFamily.Crosses (fun i => Φ.map 1 ∘ D.lower i) D.upper) :
    ∃ (m : FieldMove D) (G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
      (h : IsDecomposingTube γ fun p => G 1 (S.tube p)),
      γ.IsPreservingIsotopy G ∧ m.diagram.IsAdaptedTo C (S.withTube _ h) ∧
        (∀ i t, m.move c (family D c i t) = Φ.map 1 (family D c i t)) ∧
        ∀ i t, m.move (!c) (family D (!c) i t) = family D (!c) i t := by
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : T2Space D.Surface := D.isEmbedding.t2Space
  have hopen : IsOpen (avoidedEdge C c)ᶜ := by
    cases c
    exacts [C.isClosed_edgeB.isOpen_compl, C.isClosed_edgeA.isOpen_compl]
  obtain ⟨O, hOo, hLO, hOE, hOc⟩ := exists_open_between_and_isCompact_closure hL hopen
    hLE.subset_compl_right
  have hfix : ∀ y ∉ L, Φ.map 1 y = y := fun y hy => Φ.map_eq_self 1 y hy
  have hid : ∀ A : Set M, A ⊆ range D.inclusion →
      A = D.inclusion '' (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞ '' (D.inclusion ⁻¹' A)) :=
    fun A hA => by
      simp only [Diffeomorph.coe_refl, image_id, image_preimage_eq_inter_range]
      exact (inter_eq_left.2 hA).symm
  have hrange : ∀ (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (p : M),
      ascendingTrace w D.height p ⊆ range D.inclusion ∧
        ascendingTrace w (fun q => -D.height q) p ⊆ range D.inclusion := fun w p =>
    ⟨fun q hq => D.range_inclusion.superset ⟨hq.1, hq.2.1⟩,
      fun q hq => D.range_inclusion.superset ⟨hq.1, neg_eq_zero.1 hq.2.1⟩⟩
  cases c
  · obtain ⟨G, h, hG, ha', hpos⟩ := exists_raised_of_isAdaptedTo ha hOc
      (subset_compl_iff_disjoint_right.1 hOE)
    obtain ⟨u, Z, hgl, hZ, huw, hlev, hswept, hB, hA⟩ :=
      exists_pushedBelow_diagram D hL hOo hLO Φ
    have H := crossed_neg_of_isAdaptedTo (O := O) ha'
      fun p hp a ha'' => hpos p ⟨hp.1, subset_closure hp.2⟩ a ha''
    have huw' : ∀ q ∉ Z, -u q = -D.field q := fun q hq => congrArg Neg.neg (huw q hq)
    let m : FieldMove D :=
      { field := u
        move := fun b => bif b then Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞ else Φ.map 1
        support := L
        isCompact_support := hL
        move_eq := fun b y hy => by cases b; exacts [hfix y hy, rfl]
        isGradientLike := hgl
        field_inclusion := fun z => hlev _ (D.range_inclusion.subset (mem_range_self z)).2
        trace_lower := hA
        trace_upper := fun j => (hB j).trans (hid _ (hrange _ _).2)
        crosses := by simpa using hcr }
    refine ⟨m, G, h, hG, m.toCircleChange.isAdaptedTo ha' (fun p t q hq => ?_) (fun d a b hda hdb => ?_)
      (fun q hq => ?_) (fun k => ?_) (fun k => ?_), fun i t => rfl, fun i t => rfl⟩
    · have h1 := H.mem_path_change_iff hZ hswept huw' (p := p) (t := -t) hq
      simp only [mem_path_neg, neg_neg] at h1
      exact h1
    · exact isMIntegralCurveOn_iff_of_neg fun e a' b' hb' _ =>
        H.isMIntegralCurveOn_change_iff hZ hswept huw' (by rw [hb']; exact hda)
    · exact huw q fun hqZ => H.notMem_of_isSwept (hswept q hqZ) hq
    · exact disjoint_range_comp_of_fixed (Φ.map 1).injective hfix hLE (ha.disjoint_lower k)
    · exact ha.disjoint_upper k
  · obtain ⟨G, h, hG, ha', hneg⟩ := exists_lowered_of_isAdaptedTo ha hOc
      (subset_compl_iff_disjoint_right.1 hOE)
    obtain ⟨u, Z, hgl, hZ, huw, hlev, hswept, hA, hB⟩ :=
      exists_pushedAbove_diagram D hL hOo hLO Φ
    have H := crossed_of_isAdaptedTo (O := O) ha'
      fun p hp a ha'' => hneg p ⟨hp.1, subset_closure hp.2⟩ a ha''
    let m : FieldMove D :=
      { field := u
        move := fun b => bif b then Φ.map 1 else Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞
        support := L
        isCompact_support := hL
        move_eq := fun b y hy => by cases b; exacts [rfl, hfix y hy]
        isGradientLike := hgl
        field_inclusion := fun z => hlev _ (D.range_inclusion.subset (mem_range_self z)).2
        trace_lower := fun i => (hA i).trans (hid _ (hrange _ _).1)
        trace_upper := hB
        crosses := by simpa using hcr }
    refine ⟨m, G, h, hG, m.toCircleChange.isAdaptedTo ha' (fun p t q hq => ?_) (fun d a b hda hdb => ?_)
      (fun q hq => ?_) (fun k => ?_) (fun k => ?_), fun i t => rfl, fun i t => rfl⟩
    · exact H.mem_path_change_iff hZ hswept huw (p := p) (t := t) hq
    · exact H.isMIntegralCurveOn_change_iff hZ hswept huw hdb
    · exact huw q fun hqZ => H.notMem_of_isSwept (hswept q hqZ) hq
    · exact ha.disjoint_lower k
    · exact disjoint_range_comp_of_fixed (Φ.map 1).injective hfix hLE (ha.disjoint_upper k)

end Sutured.Nice
