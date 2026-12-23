/-
The free ends of the graph of a decorated cobordism and the flows that end them.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bridge.Proofs.CGP.State.EndedPath
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.CGP.EndFlow
import Canon.Lemmas.CGP.GraphMeridian

/-!
# The free ends of the graph of a decorated cobordism

The free bases of the ribbons of a graph in a bordism of decorated surfaces correspond to the
marked points of the two surfaces.  Near such a base the ribbon, read in the other part of the library, runs
along the line of the collar over the marked point, framed by minus its vector.

## Main definitions

* `BordismB.otherFlow`: a framed line of a collar, read in the other part of the library.
* `CGP.CobordismGraph.endEquiv`: the free bases and the marked points.
* `CGP.CobordismGraph.markFlow`: the line over a marked point.

## Main results

* `CGP.CobordismGraph.colour_endMark`: colours and signs at the free bases.
* `CGP.CobordismGraph.exists_endFlow`: the ribbons follow the lines.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram QuantumGroup.UnrolledSl2 Set Filter Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 2} (W : BordismB M N) {F : ClosedOrientedManifold 2}
  (c : EuclideanHalfSpace 1 × F.carrier → W.carrier)

/-- The segment of a collar over `x`, with the vector `w` pushed along, read in the other
part of the library. -/
def otherFlow (x : F.carrier) (w : TangentSpace (𝓡 2) x) (u : ℝ) :
    TangentBundle (Canon.collarModel 2) W.toOther.carrier :=
  tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph
    (CGP.collarFlow c x w u)

/-- The points of the segment. -/
@[simp]
theorem otherFlow_proj (x : F.carrier) (w : TangentSpace (𝓡 2) x) (u : ℝ) :
    (W.otherFlow c x w u).proj = W.toOtherDiffeomorph (c (halfLineMk u, x)) :=
  rfl

variable {c}

/-- The segment in the collar of the other part of the library. -/
theorem otherFlow_eq (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (x : F.carrier) (w : TangentSpace (𝓡 2) x) (u : ℝ) :
    W.otherFlow c x w u =
      ⟨W.toOtherDiffeomorph (c (halfLineMk u, x)),
        Canon.differential (Canon.collarModel 2) (Canon.collarModel 2)
          (W.toOtherDiffeomorph ∘ c ∘ Prod.swap) (x, halfLineMk u) (w, 0)⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have hJ : MDifferentiable (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph :=
    W.toOtherDiffeomorph.mdifferentiable (by simp)
  have hs : MDifferentiable ((𝓡 2).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡 2))
      (Prod.swap : F.carrier × EuclideanHalfSpace 1 → EuclideanHalfSpace 1 × F.carrier) :=
    (Diffeomorph.prodComm (𝓡 2) (𝓡∂ 1) F.carrier (EuclideanHalfSpace 1) ∞).mdifferentiable
      (by simp)
  have h1 := mfderiv_comp (x, halfLineMk u) (g := W.toOtherDiffeomorph) (f := c ∘ Prod.swap)
    (hJ _) (mdifferentiable_comp_swap hc _)
  have h2 := mfderiv_comp (x, halfLineMk u) (g := c) (f := Prod.swap)
    (hc.mdifferentiable (by simp) _) (hs _)
  have h3 : mfderiv ((𝓡 2).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡 2))
      (Prod.swap : F.carrier × EuclideanHalfSpace 1 → EuclideanHalfSpace 1 × F.carrier)
      (x, halfLineMk u) =
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))).prod
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) := by
    show mfderiv _ _ (fun q : F.carrier × EuclideanHalfSpace 1 => (q.2, q.1)) _ = _
    rw [mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst]
    rfl
  rw [h3] at h2
  rw [h2] at h1
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) => L (w, 0)) h1).symm

/-- On the boundary the vector of the segment is the image of the vector under the face. -/
theorem otherFlow_snd_zero (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (x : F.carrier) (w : TangentSpace (𝓡 2) x) :
    ((W.otherFlow c x w 0).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      Canon.differential (𝓡 2) (Canon.collarModel 2)
        (fun y => W.toOtherDiffeomorph (c (halfLineMk 0, y))) x w := by
  have hJ : MDifferentiable (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph :=
    W.toOtherDiffeomorph.mdifferentiable (by simp)
  have hy : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (halfLineMk 0, y)) x :=
    (hc.mdifferentiable (by simp) _).comp x (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have h1 := mfderiv_comp x (g := W.toOtherDiffeomorph) (f := fun y => c (halfLineMk 0, y))
    (hJ _) hy
  refine Eq.trans ?_ (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) => L w) h1).symm
  show mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph _
    (CGP.collarFlow c x w 0).2 = _
  exact congrArg _ (CGP.collarFlow_snd hc x w 0)

/-- The segment is smooth up to the boundary. -/
theorem contMDiffOn_otherFlow (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (x : F.carrier) (w : TangentSpace (𝓡 2) x) :
    ContMDiffOn 𝓘(ℝ) (Canon.collarModel 2).tangent ∞ (W.otherFlow c x w) (Ici 0) :=
  (W.toOtherDiffeomorph.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn
    (CGP.contMDiffOn_collarFlow hc x w)

/-- On the boundary the velocity and the vector of the segment are independent. -/
theorem linearIndependent_otherFlow_zero
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (x : F.carrier) {w : TangentSpace (𝓡 2) x} (hw : w ≠ 0) :
    LinearIndependent ℝ
      ![(mfderivWithin 𝓘(ℝ) (Canon.collarModel 2) (fun u => (W.otherFlow c x w u).proj) (Ici 0) 0
          (1 : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
        (W.otherFlow c x w 0).2] := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Ici (0 : ℝ)) 0 :=
    (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).uniqueMDiffWithinAt
  have hp : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ (2 + 1))
      (fun u => (CGP.collarFlow c x w u).proj) (Ici 0) 0 :=
    ((Bundle.contMDiff_proj (TangentSpace (𝓡∂ (2 + 1)) : W.carrier → Type _)).comp_contMDiffOn
      (CGP.contMDiffOn_collarFlow hc x w) 0 self_mem_Ici).mdifferentiableWithinAt (by simp)
  have hd := (W.toOtherDiffeomorph.mdifferentiable (by simp) (c (halfLineMk 0, x)))
  have h := mfderiv_comp_mfderivWithin (0 : ℝ) (g := W.toOtherDiffeomorph)
    (f := fun u => (CGP.collarFlow c x w u).proj) hd hp hu
  set D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph (c (halfLineMk 0, x)) with hD
  have hinj : Function.Injective D :=
    ((W.toOtherDiffeomorph.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1
  have e := LinearIndependent.pair_iff.1 (CGP.linearIndependent_collarFlow_zero hc x hw)
  have hv := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) =>
    L (1 : ℝ)) h
  refine LinearIndependent.pair_iff.2 fun s t hst => e s t (hinj ?_)
  exact (((map_add D _ _).trans (congrArg₂ (· + ·)
    ((map_smul D s _).trans (congrArg (s • ·) hv.symm)) (map_smul D t _))).trans hst).trans
      (map_zero D).symm

end BordismB

namespace CGP

variable {r : ℕ}

/-- Two product ends over one position lie over marked points at one position. -/
theorem IsProductEnd.pt_eq {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} (hc : Function.Injective c)
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p p' : MarkedPoint r F}
    (h : IsProductEnd c N φ top a p) (h' : IsProductEnd c N φ top a p') : p.pt = p'.pt := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, hk, hk01, hklim, hg, -, hq⟩ := h
  obtain ⟨-, -, g', k', U', δ', -, haU', hδ', hk', hk01', hklim', hg', -, hq'⟩ := h'
  obtain ⟨η, hη, hcov⟩ := exists_eq_height_near_face hδ hk hk01 top hklim
  obtain ⟨η', hη', hcov'⟩ := exists_eq_height_near_face hδ' hk' hk01' top hklim'
  obtain ⟨u, hu, hku⟩ := hcov (min η η' / 2) ⟨half_pos (lt_min hη.1 hη'.1),
    (half_lt_self (lt_min hη.1 hη'.1)).trans_le (min_le_left _ _)⟩
  obtain ⟨u', hu', hku'⟩ := hcov' (min η η' / 2) ⟨half_pos (lt_min hη.1 hη'.1),
    (half_lt_self (lt_min hη.1 hη'.1)).trans_le (min_le_right _ _)⟩
  have e : c (halfLineMk u, g a.1) = c (halfLineMk u', g' a.1) := by
    rw [← (hq a.1 haU u hu).2, ← (hq' a.1 haU' u' hu').2, hku, hku']
  rw [← hg, ← hg']
  exact congrArg Prod.snd (hc e)

/-- Product ends over marked points at one position are at one position. -/
theorem IsProductEnd.position_eq {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    (hφ : InjOn φ N) {top : Bool} {a a' : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool}
    {p p' : MarkedPoint r F} (h : IsProductEnd c N φ top a p)
    (h' : IsProductEnd c N φ top a' p') (hpp : p.pt = p'.pt) : a.1 = a'.1 := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, -, -, hg, -, hq⟩ := h
  obtain ⟨-, -, g', k', U', δ', -, haU', hδ', -, -, -, hg', -, hq'⟩ := h'
  set u := min δ δ' / 2 with hu
  have h0 : 0 < min δ δ' := lt_min hδ hδ'
  obtain ⟨m1, e1⟩ := hq a.1 haU u ⟨half_pos h0, (half_lt_self h0).trans_le (min_le_left _ _)⟩
  obtain ⟨m2, e2⟩ := hq' a'.1 haU' u ⟨half_pos h0, (half_lt_self h0).trans_le (min_le_right _ _)⟩
  have e := hφ m1 m2 (by rw [e1, e2, hg, hg', hpp])
  exact Prod.ext (congrArg Prod.fst e :) (congrArg (fun z => z.2.1) e :)

variable [NeZero r] {S S' : DecoratedSurface r}
  {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)

namespace CobordismGraph

/-- The free base `b` of a ribbon ends at the marked point `m`. -/
def IsEndMark (b : Fin T.diagram.graph.ribbons × Bool) : S.marks ⊕ S'.marks → Prop :=
  Sum.elim
    (fun p => ∃ a ∈ T.bottom.pts, T.diagram.strand b.1 (level b.2) = (a.1.1, a.1.2, level false) ∧
      ∃ h, IsProductEnd W.inCollar T.nhd (T.chart h) false a p.1)
    (fun p => ∃ a ∈ T.top.pts, T.diagram.strand b.1 (level b.2) = (a.1.1, a.1.2, level true) ∧
      ∃ h, IsProductEnd W.outCollar T.nhd (T.chart h) true a p.1)

variable {T}

/-- The data of a free base at a point of a face. -/
theorem free_end_at {b : Fin T.diagram.graph.ribbons × Bool} (hb : T.diagram.graph.IsFree b)
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool}
    (ha : a ∈ (if top then T.top else T.bottom).pts)
    (he : T.diagram.strand b.1 (level b.2) = (a.1.1, a.1.2, level top)) :
    T.diagram.colouring.ribbon b.1 = a.2.2.1 ∧ a.2.2.2 = T.diagram.graph.upward b top ∧
      IsVerticalEnd (T.diagram.strand b.1) (T.diagram.framing b.1) b.2 top a.1 a.2.1 := by
  obtain ⟨top', a', ha', h1, h2, h3⟩ := T.diagram.free_end b hb
  have e := h3.1.symm.trans he
  simp only [Prod.mk.injEq] at e
  obtain ⟨ex, ey, ez⟩ := e
  obtain rfl : top' = top := by
    cases top' <;> cases top <;> simp [level] at ez <;> rfl
  obtain rfl : a' = a :=
    Boundary.position_injective _ a' ha' a ha (Prod.ext ex ey)
  exact ⟨h1, h2, h3⟩

/-- Colours and signs at the free bases. -/
theorem colour_endMark {b : Fin T.diagram.graph.ribbons × Bool}
    (hb : T.diagram.graph.IsFree b) {m : S.marks ⊕ S'.marks} (hm : T.IsEndMark b m) :
    Sum.elim
      (fun p : S.marks => T.diagram.colouring.ribbon b.1 = p.1.colour ∧
        p.1.positive = T.diagram.graph.upward b false)
      (fun p : S'.marks => T.diagram.colouring.ribbon b.1 = p.1.colour ∧
        p.1.positive = T.diagram.graph.upward b true) m := by
  rcases m with p | p <;> obtain ⟨a, ha, he, h, hP⟩ := hm
  · obtain ⟨h1, h2, -⟩ := free_end_at hb (top := false) ha he
    exact ⟨h1.trans hP.1, hP.2.1.symm.trans h2⟩
  · obtain ⟨h1, h2, -⟩ := free_end_at hb (top := true) ha he
    exact ⟨h1.trans hP.1, hP.2.1.symm.trans h2⟩

/-- A free base ends at one marked point. -/
theorem existsUnique_endMark {b : Fin T.diagram.graph.ribbons × Bool}
    (hb : T.diagram.graph.IsFree b) : ∃! m, T.IsEndMark b m := by
  obtain ⟨top, a, ha, -, -, hend, -, -⟩ := T.diagram.free_end b hb
  cases top
  · obtain ⟨p, hp, h, hP⟩ := T.bottom_end a ha
    refine ⟨Sum.inl ⟨p, hp⟩, ⟨a, ha, hend, h, hP⟩, ?_⟩
    rintro (⟨p', hp'⟩ | ⟨p', hp'⟩) ⟨a', ha', e, h', hP'⟩ <;> have e' := hend.symm.trans e <;>
      simp only [Prod.mk.injEq] at e'
    · obtain rfl := T.bottom.position_injective a ha a' ha' (Prod.ext e'.1 e'.2.1)
      exact congrArg Sum.inl (Subtype.ext (S.injOn_pt hp' hp
        (IsProductEnd.pt_eq W.isOpenEmbedding_inCollar.injective hP' hP)))
    · exact absurd e'.2.2 (by simp [level])
  · obtain ⟨p, hp, h, hP⟩ := T.top_end a ha
    refine ⟨Sum.inr ⟨p, hp⟩, ⟨a, ha, hend, h, hP⟩, ?_⟩
    rintro (⟨p', hp'⟩ | ⟨p', hp'⟩) ⟨a', ha', e, h', hP'⟩ <;> have e' := hend.symm.trans e <;>
      simp only [Prod.mk.injEq] at e'
    · exact absurd e'.2.2 (by simp [level])
    · obtain rfl := T.top.position_injective a ha a' ha' (Prod.ext e'.1 e'.2.1)
      exact congrArg Sum.inr (Subtype.ext (S'.injOn_pt hp' hp
        (IsProductEnd.pt_eq W.isOpenEmbedding_outCollar.injective hP' hP)))

variable (T)

/-- A marked point is the end of a free base. -/
theorem exists_endMark (m : S.marks ⊕ S'.marks) :
    ∃ b, T.diagram.graph.IsFree b ∧ T.IsEndMark b m := by
  rcases m with ⟨p, hp⟩ | ⟨p, hp⟩
  · obtain ⟨a, ha, h, hP⟩ := T.marks_bottom p hp
    obtain ⟨b, hb, he⟩ := T.diagram.boundary_covered false a ha
    exact ⟨b, hb, a, ha, he, h, hP⟩
  · obtain ⟨a, ha, h, hP⟩ := T.marks_top p hp
    obtain ⟨b, hb, he⟩ := T.diagram.boundary_covered true a ha
    exact ⟨b, hb, a, ha, he, h, hP⟩

variable {T}

/-- A marked point is the end of one free base. -/
theorem endMark_injective {b b' : Fin T.diagram.graph.ribbons × Bool}
    (hb : T.diagram.graph.IsFree b) {m : S.marks ⊕ S'.marks} (h : T.IsEndMark b m)
    (h' : T.IsEndMark b' m) : b = b' := by
  have key : T.diagram.strand b.1 (level b.2) = T.diagram.strand b'.1 (level b'.2) := by
    rcases m with p | p <;> obtain ⟨a, -, e, hn, hP⟩ := h <;> obtain ⟨a', -, e', _, hP'⟩ := h' <;>
      rw [e, e', IsProductEnd.position_eq (T.injOn_chart hn) hP hP' rfl]
  obtain ⟨hr, hs⟩ := T.diagram.strand_injective _ _ _ _
    (by cases b.2 <;> simp [level]) (by cases b'.2 <;> simp [level]) key
  have hl : level b.2 = level b'.2 := hs.resolve_right fun h1 => by simp [hb.1] at h1
  exact Prod.ext hr (by revert hl; cases b.2 <;> cases b'.2 <;> simp [level])

variable (T)

/-- The free bases of the ribbons and the marked points of the two surfaces. -/
def endEquiv : {b // T.diagram.graph.IsFree b} ≃ S.marks ⊕ S'.marks :=
  Equiv.ofBijective (fun b => (existsUnique_endMark b.2).exists.choose)
    ⟨fun b b' (h : (existsUnique_endMark b.2).exists.choose =
        (existsUnique_endMark b'.2).exists.choose) => Subtype.ext (endMark_injective b.2
      (existsUnique_endMark b.2).exists.choose_spec
      (h ▸ (existsUnique_endMark b'.2).exists.choose_spec)),
    fun m => by
      obtain ⟨b, hb, hm⟩ := T.exists_endMark m
      exact ⟨⟨b, hb⟩,
        (existsUnique_endMark hb).unique (existsUnique_endMark hb).exists.choose_spec hm⟩⟩

/-- A free base ends at its marked point. -/
theorem isEndMark_endEquiv (b : {b // T.diagram.graph.IsFree b}) :
    T.IsEndMark b.1 (T.endEquiv b) :=
  (existsUnique_endMark b.2).exists.choose_spec

/-- The line of the collar over a marked point, framed by minus its vector. -/
def markFlow (W : BordismB S.surface S'.surface) : S.marks ⊕ S'.marks → ℝ → TangentBundle (Canon.collarModel 2) W.toOther.carrier :=
  Sum.elim (fun p => W.otherFlow W.inCollar p.1.pt (-p.1.vec))
    fun p => W.otherFlow W.outCollar p.1.pt (-p.1.vec)

/-- The graph's embedding, read in the other part of the library, embeds its domain. -/
theorem isEmbeddingOn_comp (h : T.nhd.Nonempty) :
    IsEmbeddingOn (Canon.collarModel 2) (W.toOtherDiffeomorph ∘ T.chart h) T.nhd where
  isOpen := T.isOpen_nhd
  smooth := W.toOtherDiffeomorph.contMDiff.comp_contMDiffOn (T.contMDiffOn_chart h)
  injOn := W.toOtherDiffeomorph.injective.comp_injOn (T.injOn_chart h)
  immersed p hp := by
    rw [mfderiv_comp p (W.toOtherDiffeomorph.mdifferentiable (by simp) _)
      (((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hp)).mdifferentiableAt
        (by simp))]
    exact ((W.toOtherDiffeomorph.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
      (T.preservesAt_chart h p hp).bijective_mfderiv.1

variable {T} in
/-- A ribbon follows the line over a point of a face where it ends. -/
theorem exists_endFlow_at (h : T.nhd.Nonempty) {F : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Function.Injective c)
    {b : Fin T.diagram.graph.ribbons × Bool} (hb : T.diagram.graph.IsFree b) {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool}
    (ha : a ∈ (if top then T.top else T.bottom).pts)
    (he : T.diagram.strand b.1 (level b.2) = (a.1.1, a.1.2, level top))
    {p : MarkedPoint r F} (hP : IsProductEnd c T.nhd (T.chart h) top a p) :
    ∃ E : T.diagram.EndFlow (Canon.collarModel 2) (W.toOtherDiffeomorph ∘ T.chart h) T.nhd b,
      E.flow = W.otherFlow c p.pt (-p.vec) := by
  obtain ⟨ρ, e⟩ := b
  obtain ⟨hcol, hdir, hend⟩ := free_end_at hb ha he
  obtain ⟨ε₀, hε₀, hvert, -⟩ := T.diagram.exists_vertical_near hb ha hcol hdir hend
  set γ : ℝ → ℝ × ℝ × ℝ := fun τ => T.diagram.strand ρ (dirParam (!e) τ) with hγ
  have hin : ∀ τ : ℝ, dirParam (!e) τ = level e - outward e * τ := fun τ => by
    cases e <;> simp [dirParam, level, outward]
  have hto : Tendsto (dirParam (!e)) (𝓝[>] 0) (𝓝[Icc 0 1] (level e)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa [(dirParam_zero_one (!e)).1] using
        ((contDiff_dirParam (!e)).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with τ hτ using
        dirParam_mem_Icc (Ioo_subset_Icc_self hτ)
  obtain ⟨ε₁, hε₁, hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hto.eventually hend.2.2)
  set ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀.1 hε₁
  have hγd : ∀ τ, HasDerivAt γ
      ((-outward e) • deriv (T.diagram.strand ρ) (dirParam (!e) τ)) τ := by
    intro τ
    have h1 : HasDerivAt (dirParam (!e)) (-outward e) τ := by
      rw [show dirParam (!e) = fun u => level e - outward e * u from funext hin]
      simpa using ((hasDerivAt_id τ).const_mul (outward e)).const_sub (level e)
    exact ((((T.diagram.strand_contDiff ρ).differentiable (by simp)) _).hasDerivAt).scomp τ h1
  have hdata : ∀ τ ∈ Ioo 0 ε, γ τ ∈ openCube ∧ ((γ τ).1 = a.1.1 ∧ (γ τ).2.1 = a.1.2) ∧
      T.diagram.framing ρ (dirParam (!e) τ) = (a.2.1.1, a.2.1.2, 0) ∧ deriv γ τ ≠ 0 := by
    intro τ hτ
    obtain ⟨hcube, a', ha', -, -, -, -, k, hk, hpos⟩ := hvert τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hx, hy, hν⟩ := hnear ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
    refine ⟨by simp only [hγ, hin]; exact hcube, ⟨hx, hy⟩, hν.trans hend.2.1, ?_⟩
    rw [(hγd τ).deriv, show deriv (T.diagram.strand ρ) (dirParam (!e) τ) = (0, 0, k) by
      rw [hin]; exact hk]
    intro h0
    have h2 : -outward e * k = 0 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) h0
    have hk0 : k = 0 := (mul_eq_zero.1 h2).resolve_left (by cases e <;> simp [outward])
    simp [hk0] at hpos
  have hγs : ContDiff ℝ ∞ γ := (T.diagram.strand_contDiff ρ).comp (contDiff_dirParam _)
  have hlim : Tendsto (fun τ => depth top (γ τ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : depth top (γ 0) = 0 := by
      simp only [hγ, (dirParam_zero_one (!e)).1, Bool.not_not, hend.1, depth]
      simp
    have := ((((continuous_depth top).comp hγs.continuous).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    rw [Function.comp_apply, h0] at this
    exact this
  obtain ⟨ε', hε', κ, hκ, hκd, hκpos, hκlim, hflow⟩ :=
    IsProductEnd.exists_clock hc hinj T.isOpen_nhd (T.contMDiffOn_chart h)
      (fun z hz => (T.preservesAt_chart h z hz).bijective_mfderiv.1) hP hε hγs.contDiffOn
      (fun τ hτ => (hdata τ hτ).2.1) (fun τ hτ => (hdata τ hτ).1)
      (fun τ hτ => (hdata τ hτ).2.2.2) hlim
  refine ⟨⟨W.otherFlow c p.pt (-p.vec), ε', κ, hε'.1, hκ, hκd, hκpos, hκlim,
    W.contMDiffOn_otherFlow hc _ _,
    W.linearIndependent_otherFlow_zero hc _ (neg_ne_zero.2 p.vec_ne_zero), fun τ hτ => ?_⟩, rfl⟩
  obtain ⟨hmem, hpt, hvec⟩ := hflow τ hτ
  refine ⟨hmem, ?_⟩
  rw [tangentMap_comp_at _ (W.toOtherDiffeomorph.mdifferentiable (by simp) _)
    (((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hmem)).mdifferentiableAt
      (by simp))]
  refine congrArg (tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph) ?_
  refine Bundle.TotalSpace.ext hpt.symm (heq_of_eq ?_)
  show _ = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (γ τ)
    (T.diagram.framing ρ (dirParam (!e) τ))
  rw [(hdata τ ⟨hτ.1, hτ.2.trans_le hε'.2⟩).2.2.1]
  exact hvec.symm

/-- **The ribbons follow the lines at their free ends.** -/
theorem exists_endFlow (h : T.nhd.Nonempty) (b : Fin T.diagram.graph.ribbons × Bool)
    (hb : T.diagram.graph.IsFree b) :
    ∃ E : T.diagram.EndFlow (Canon.collarModel 2) (W.toOtherDiffeomorph ∘ T.chart h) T.nhd b,
      E.flow = markFlow W (T.endEquiv ⟨b, hb⟩) := by
  have hm := T.isEndMark_endEquiv ⟨b, hb⟩
  generalize T.endEquiv ⟨b, hb⟩ = m at hm ⊢
  rcases m with p | p <;> obtain ⟨a, ha, he, _, hP⟩ := hm
  · exact exists_endFlow_at h W.isLocalDiffeomorph_inCollar W.isOpenEmbedding_inCollar.injective
      hb (top := false) ha he hP
  · exact exists_endFlow_at h W.isLocalDiffeomorph_outCollar W.isOpenEmbedding_outCollar.injective
      hb (top := true) ha he hP

end CobordismGraph

end CGP

end
