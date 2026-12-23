/-
Relabelling the incoming end of a decorated cobordism along a diffeomorphism of decorated
surfaces.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.CGP.CylinderGraph
import Canon.Lemmas.CGP.SumCylinder

/-!
# Relabelling the incoming end of a decorated cobordism

A diffeomorphism `f` from the surface of a decorated surface `S₀` to that of `S` which
preserves orientation, carries the marked points of `S₀` onto those of `S` and the base points
to base points, and pulls the class of `S` back to that of `S₀`, turns a decorated cobordism
from `S` to `S'` into one from `S₀` to `S'`: the manifold, the graph, the class and the weight
are kept, and the incoming end is parametrised through `f`.

## Main definitions

* `CGP.DecoratedCobordism.relabelIn M f hf hmarks hbase hclass`: the relabelled cobordism.
* `CGP.DecoratedCobordism.evalPath_relabelIn`: its class has the values of the class of `M`.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 Set Filter

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-! ### The graph -/

omit [NeZero r] in
/-- A product end over the image of a marked point `p` under a diffeomorphism `f` is a product
end over `p` itself, for the collar read through `f`. -/
theorem IsProductEnd.relabel {F F' : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F'.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool}
    (f : F.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F'.carrier) {p : MarkedPoint r F}
    (h : IsProductEnd c N φ top a (MarkedPoint.map f p)) :
    IsProductEnd (c ∘ Prod.map id f) N φ top a p := by
  obtain ⟨hc, hd, g, k, U, δ, hU, haU, hδ, hk, hk2, hk3, hg, hdg, hform⟩ := h
  have hg' : g a.1 = f p.pt := hg
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := by
    by_contra hnd
    rw [mfderiv_zero_of_not_mdifferentiableAt hnd] at hdg
    exact (MarkedPoint.map f p).vec_ne_zero (neg_eq_zero.1 hdg.symm)
  have hs : MDifferentiableAt (𝓡 2) (𝓡 2) f.symm (g a.1) :=
    f.symm.mdifferentiable (by simp) _
  have h3 := mfderiv_comp a.1 hs hgd
  have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => f.symm (g q)) a.1 a.2.1 =
      mfderiv (𝓡 2) (𝓡 2) f.symm (g a.1) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 a.2.1) :=
    congrArg (fun L => L a.2.1) h3
  have key : ∀ (y : F'.carrier), y = f p.pt → ∀ v : TangentSpace (𝓡 2) y,
      v = -mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec → mfderiv (𝓡 2) (𝓡 2) f.symm y v = -p.vec := by
    rintro y rfl v rfl
    exact (ContinuousLinearMap.map_neg (mfderiv (𝓡 2) (𝓡 2) f.symm (f p.pt))
      (mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec)).trans
      (congrArg Neg.neg (mfderiv_symm_apply_mfderiv f p.pt p.vec))
  refine ⟨hc, hd, fun q => f.symm (g q), k, U, δ, hU, haU, hδ, hk, hk2, hk3, ?_, ?_, ?_⟩
  · show f.symm (g a.1) = p.pt
    rw [hg']
    exact f.symm_apply_apply p.pt
  · rw [h4]
    exact key _ hg' _ hdg
  · intro q hq u hu
    obtain ⟨h1, h2⟩ := hform q hq u hu
    refine ⟨h1, ?_⟩
    rw [h2]
    show c (Manifold.halfLineMk u, g q) = c (Manifold.halfLineMk u, f (f.symm (g q)))
    rw [f.apply_symm_apply]

namespace DecoratedCobordism

variable {S₀ S S' : DecoratedSurface r} (M : DecoratedCobordism S S')
  (f : S₀.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
  (hf : S₀.surface.orientation.Preserves S.surface.orientation f)

/-- Every lower end of the graph is a product end over a marked point of `S₀`, for the
incoming collar read through `f`. -/
theorem bottom_end_relabelIn (hmarks : MarkedPoint.map f '' S₀.marks = S.marks) :
    ∀ a ∈ M.graph.bottom.pts, ∃ p ∈ S₀.marks, ∃ h,
      IsProductEnd (M.toBordismB.relabelIn f hf).inCollar M.graph.nhd (M.graph.chart h) false a
        p := by
  intro a ha
  obtain ⟨p', hp', h, hend⟩ := M.graph.bottom_end a ha
  rw [← hmarks] at hp'
  obtain ⟨p, hp, rfl⟩ := hp'
  exact ⟨p, hp, h, hend.relabel f⟩

/-- Over every marked point of `S₀` there is a lower end of the graph, a product end for the
incoming collar read through `f`. -/
theorem marks_bottom_relabelIn (hmarks : MarkedPoint.map f '' S₀.marks = S.marks) :
    ∀ p ∈ S₀.marks, ∃ a ∈ M.graph.bottom.pts, ∃ h,
      IsProductEnd (M.toBordismB.relabelIn f hf).inCollar M.graph.nhd (M.graph.chart h) false a
        p := by
  intro p hp
  obtain ⟨a, ha, h, hend⟩ :=
    M.graph.marks_bottom (MarkedPoint.map f p) (hmarks ▸ mem_image_of_mem _ hp)
  exact ⟨a, ha, h, hend.relabel f⟩

/-- The graph of a decorated cobordism, as a graph in the bordism whose incoming end is read
through a diffeomorphism `f` which carries the marked points onto the marked points: the same
drawing and the same embedding. -/
def relabelInGraph (hmarks : MarkedPoint.map f '' S₀.marks = S.marks) :
    CobordismGraph (S := S₀) (S' := S') (M.toBordismB.relabelIn f hf) where
  bottom := M.graph.bottom
  top := M.graph.top
  diagram := M.graph.diagram
  nhd := M.graph.nhd
  chart := M.graph.chart
  isOpen_nhd := M.graph.isOpen_nhd
  support_subset_nhd := M.graph.support_subset_nhd
  contMDiffOn_chart := M.graph.contMDiffOn_chart
  injOn_chart := M.graph.injOn_chart
  preservesAt_chart := M.graph.preservesAt_chart
  bottom_end := M.bottom_end_relabelIn f hf hmarks
  marks_bottom := M.marks_bottom_relabelIn f hf hmarks
  top_end := M.graph.top_end
  marks_top := M.graph.marks_top

/-- The relabelled graph has the points of the graph. -/
theorem support_relabelInGraph (hmarks : MarkedPoint.map f '' S₀.marks = S.marks) :
    (M.relabelInGraph f hf hmarks).support = M.graph.support := by
  have h : (M.toBordismB.relabelIn f hf).inEnd '' (MarkedPoint.pt '' S₀.marks) =
      M.toBordismB.inEnd '' (MarkedPoint.pt '' S.marks) := by
    rw [← hmarks, MarkedPoint.pt_image_map]
    simp only [image_image]
    rfl
  unfold CobordismGraph.support
  rw [h]
  rfl

/-! ### The class and the decorated cobordism -/

/-- The complement of the relabelled graph, mapped identically to the complement of the
graph. -/
def relabelInCompl (hmarks : MarkedPoint.map f '' S₀.marks = S.marks) :
    C(↥((M.relabelInGraph f hf hmarks).support)ᶜ, ↥(M.graph.support)ᶜ) :=
  ⟨fun y => ⟨y.1, fun h => y.2 ((M.support_relabelInGraph f hf hmarks).ge h)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The base points of the relabelled graph are base points of the graph. -/
theorem mapsTo_relabelInCompl (hmarks : MarkedPoint.map f '' S₀.marks = S.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S.base) :
    MapsTo (M.relabelInCompl f hf hmarks) (M.relabelInGraph f hf hmarks).basePoints
      M.graph.basePoints := by
  rintro y (⟨_, ⟨i, rfl⟩, hx⟩ | h)
  · obtain ⟨j, hj⟩ := hbase i
    exact Or.inl ⟨S.base j, ⟨j, rfl⟩, by rw [hj]; exact hx⟩
  · exact Or.inr h

/-- The class of the relabelled cobordism restricts to the class of `S₀` on the incoming
end. -/
theorem restrict_in_relabelIn (hmarks : MarkedPoint.map f '' S₀.marks = S.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S₀.cohomologyClass S.cohomologyClass) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (M.toBordismB.relabelIn f hf).inEnd S₀.cohomologyClass
      (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (M.relabelInCompl f hf hmarks) (M.mapsTo_relabelInCompl f hf hmarks hbase)
        M.cohomologyClass) := by
  obtain ⟨fc, hfc, hvalc, hmapc⟩ := hclass
  obtain ⟨fi, hfi, hvali, hmapi⟩ := M.restrict_in
  have hval : ∀ z, ((fi (fc z)).1 : M.toBordismB.carrier) =
      (M.toBordismB.relabelIn f hf).inEnd z.1 := fun z => by
    rw [hvali, hvalc]
    rfl
  let fi' : C(↥(MarkedPoint.pt '' S₀.marks)ᶜ, ↥((M.relabelInGraph f hf hmarks).support)ᶜ) :=
    ⟨fun z => ⟨(fi (fc z)).1, fun h =>
        (fi (fc z)).2 ((M.support_relabelInGraph f hf hmarks).le h)⟩,
      (continuous_subtype_val.comp (fi.continuous.comp fc.continuous)).subtype_mk _⟩
  have hfi' : MapsTo fi' (Subtype.val ⁻¹' range S₀.base)
      (M.relabelInGraph f hf hmarks).basePoints :=
    fun z hz => Or.inl ⟨z.1, hz, (hval z).symm⟩
  have hcomp : (M.relabelInCompl f hf hmarks).comp fi' = fi.comp fc :=
    ContinuousMap.ext fun z => Subtype.ext rfl
  have hfic : MapsTo (fi.comp fc) (Subtype.val ⁻¹' range S₀.base) M.graph.basePoints :=
    fun z hz => hfi (hfc hz)
  refine ⟨fi', hfi', hval, ?_⟩
  rw [relativeCohomology.map_map ℤ _ 1 (M.relabelInCompl f hf hmarks) fi'
      (M.mapsTo_relabelInCompl f hf hmarks hbase) hfi' M.cohomologyClass
      ((M.mapsTo_relabelInCompl f hf hmarks hbase).comp hfi'),
    relativeCohomology.map_congr ℤ _ 1 _ hfic hcomp,
    ← relativeCohomology.map_map ℤ _ 1 fi fc hfi hfc M.cohomologyClass, hmapi, hmapc]

/-- The class of the relabelled cobordism restricts to the class of `S'` on the outgoing
end. -/
theorem restrict_out_relabelIn (hmarks : MarkedPoint.map f '' S₀.marks = S.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S.base) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (M.toBordismB.relabelIn f hf).outEnd S'.cohomologyClass
      (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (M.relabelInCompl f hf hmarks) (M.mapsTo_relabelInCompl f hf hmarks hbase)
        M.cohomologyClass) := by
  obtain ⟨fo, hfo, hvalo, hmapo⟩ := M.restrict_out
  let fo' : C(↥(MarkedPoint.pt '' S'.marks)ᶜ, ↥((M.relabelInGraph f hf hmarks).support)ᶜ) :=
    ⟨fun z => ⟨(fo z).1, fun h => (fo z).2 ((M.support_relabelInGraph f hf hmarks).le h)⟩,
      (continuous_subtype_val.comp fo.continuous).subtype_mk _⟩
  have hfo' : MapsTo fo' (Subtype.val ⁻¹' range S'.base)
      (M.relabelInGraph f hf hmarks).basePoints :=
    fun z hz => Or.inr ⟨z.1, hz, (hvalo z).symm⟩
  have hcomp : (M.relabelInCompl f hf hmarks).comp fo' = fo :=
    ContinuousMap.ext fun z => Subtype.ext rfl
  refine ⟨fo', hfo', hvalo, ?_⟩
  rw [relativeCohomology.map_map ℤ _ 1 (M.relabelInCompl f hf hmarks) fo'
      (M.mapsTo_relabelInCompl f hf hmarks hbase) hfo' M.cohomologyClass
      ((M.mapsTo_relabelInCompl f hf hmarks hbase).comp hfo'),
    relativeCohomology.map_congr ℤ _ 1 _ hfo hcomp, hmapo]

/-- A loop in the complement of the graph is a loop in the complement of the relabelled graph,
on which the class of the relabelled cobordism has the value of the class of `M`. -/
theorem exists_loop_relabelIn (hmarks : MarkedPoint.map f '' S₀.marks = S.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S.base) (y : ↥(M.graph.support)ᶜ) (γ : Path y y) :
    ∃ (y' : ↥((M.relabelInGraph f hf hmarks).support)ᶜ) (γ' : Path y' y'),
      (y'.1 : M.toBordismB.carrier) = y.1 ∧ (∀ t, ((γ' t).1 : M.toBordismB.carrier) = (γ t).1) ∧
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ'
          (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
            (M.relabelInCompl f hf hmarks) (M.mapsTo_relabelInCompl f hf hmarks hbase)
            M.cohomologyClass) =
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          M.cohomologyClass := by
  have hsub : ∀ w : M.toBordismB.carrier, w ∉ M.graph.support →
      w ∉ (M.relabelInGraph f hf hmarks).support :=
    fun w hw h => hw ((M.support_relabelInGraph f hf hmarks).le h)
  refine ⟨⟨y.1, hsub _ y.2⟩,
    { toFun := fun t => ⟨(γ t).1, hsub _ (γ t).2⟩
      continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
      source' := Subtype.ext (show (γ 0).1 = y.1 from congrArg Subtype.val γ.source)
      target' := Subtype.ext (show (γ 1).1 = y.1 from congrArg Subtype.val γ.target) },
    rfl, fun _ => rfl, ?_⟩
  rw [relativeCohomology.evalLoop_map]
  rfl

/-- The colours of the ribbons of the relabelled graph are homogeneous of the degrees given by
the class of the relabelled cobordism on the meridians. -/
theorem compatible_relabelIn (hmarks : MarkedPoint.map f '' S₀.marks = S.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S.base)
    (ρ : Fin (M.relabelInGraph f hf hmarks).diagram.graph.ribbons) :
    ∃ (h : (M.relabelInGraph f hf hmarks).nhd.Nonempty) (p u v : ℝ × ℝ × ℝ)
      (y : ↥((M.relabelInGraph f hf hmarks).support)ᶜ) (γ : Path y y),
      (M.relabelInGraph f hf hmarks).diagram.IsMeridianDisc ρ p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
        p + a • u + b • v ∈ (M.relabelInGraph f hf hmarks).nhd) ∧
      (∀ t : unitInterval, (γ t : (M.toBordismB.relabelIn f hf).carrier) =
        (M.relabelInGraph f hf hmarks).chart h
          (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
            (M.relabelInCompl f hf hmarks) (M.mapsTo_relabelInCompl f hf hmarks hbase)
            M.cohomologyClass))
        ((M.relabelInGraph f hf hmarks).diagram.colouring.ribbon ρ) := by
  obtain ⟨h, p, u, v, y, γ, hdisc, hnhd, hγ, hdeg⟩ := M.compatible ρ
  obtain ⟨y', γ', -, hγ', hev⟩ := M.exists_loop_relabelIn f hf hmarks hbase y γ
  refine ⟨h, p, u, v, y', γ', hdisc, hnhd, fun t => (hγ' t).trans (hγ t), ?_⟩
  rw [hev]
  exact hdeg

/-- The components of the relabelled cobordism that do not meet its incoming end are
admissible. -/
theorem admissible_relabelIn (hmarks : MarkedPoint.map f '' S₀.marks = S.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S.base) (x : (M.toBordismB.relabelIn f hf).carrier)
    (hx : Disjoint (connectedComponent x) (range (M.toBordismB.relabelIn f hf).inEnd)) :
    (∃ (y : ↥((M.relabelInGraph f hf hmarks).support)ᶜ) (γ : Path y y),
        (y : (M.toBordismB.relabelIn f hf).carrier) ∈ connectedComponent x ∧
        ∀ n : ℤ, relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
            (M.relabelInCompl f hf hmarks) (M.mapsTo_relabelInCompl f hf hmarks hbase)
            M.cohomologyClass) ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ (h : (M.relabelInGraph f hf hmarks).nhd.Nonempty)
        (ρ : Fin (M.relabelInGraph f hf hmarks).diagram.graph.ribbons) (s : ℝ),
        s ∈ Ioo (0 : ℝ) 1 ∧
        (M.relabelInGraph f hf hmarks).chart h
          ((M.relabelInGraph f hf hmarks).diagram.strand ρ s) ∈ connectedComponent x ∧
        CategoryTheory.Projective
          ((M.relabelInGraph f hf hmarks).diagram.colouring.ribbon ρ) := by
  have hrange : range (M.toBordismB.relabelIn f hf).inEnd = range M.toBordismB.inEnd := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨f z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨f.symm z, congrArg M.toBordismB.inEnd (f.apply_symm_apply z)⟩
  rw [hrange] at hx
  rcases M.admissible x hx with ⟨y, γ, hy, hne⟩ | ⟨h, ρ, s, hs, hmem, hproj⟩
  · obtain ⟨y', γ', hy', -, hev⟩ := M.exists_loop_relabelIn f hf hmarks hbase y γ
    refine Or.inl ⟨y', γ', ?_, fun n => ?_⟩
    · rw [hy']
      exact hy
    · rw [hev]
      exact hne n
  · exact Or.inr ⟨h, ρ, s, hs, hmem, hproj⟩

/-- The decorated cobordism `M` from `S` to `S'` with its incoming end read through a
diffeomorphism `f` from the surface of `S₀` to that of `S`, which preserves orientation,
carries the marked points onto the marked points and the base points to base points, and pulls
the class of `S` back to the class of `S₀`: a decorated cobordism from `S₀` to `S'` with the
manifold, the graph, the class and the weight of `M`. -/
def relabelIn (hmarks : MarkedPoint.map f '' S₀.marks = S.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S₀.cohomologyClass S.cohomologyClass) : DecoratedCobordism S₀ S' where
  toBordismB := M.toBordismB.relabelIn f hf
  graph := M.relabelInGraph f hf hmarks
  cohomologyClass := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (M.relabelInCompl f hf hmarks) (M.mapsTo_relabelInCompl f hf hmarks hbase) M.cohomologyClass
  restrict_in := M.restrict_in_relabelIn f hf hmarks hbase hclass
  restrict_out := M.restrict_out_relabelIn f hf hmarks hbase
  compatible := M.compatible_relabelIn f hf hmarks hbase
  weight := M.weight
  admissible := M.admissible_relabelIn f hf hmarks hbase

/-- The value of the class of the relabelled cobordism on a path between base points is the
value of the class of `M` on the same path. -/
theorem evalPath_relabelIn (hmarks : MarkedPoint.map f '' S₀.marks = S.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S₀.cohomologyClass S.cohomologyClass)
    (y₀ y₁ : ↥((M.relabelIn f hf hmarks hbase hclass).graph.support)ᶜ)
    (h₀ : y₀ ∈ (M.relabelIn f hf hmarks hbase hclass).graph.basePoints)
    (h₁ : y₁ ∈ (M.relabelIn f hf hmarks hbase hclass).graph.basePoints) (γ : Path y₀ y₁) :
    relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
        (M.relabelIn f hf hmarks hbase hclass).cohomologyClass =
      relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        (M.mapsTo_relabelInCompl f hf hmarks hbase h₀)
        (M.mapsTo_relabelInCompl f hf hmarks hbase h₁)
        (γ.map (M.relabelInCompl f hf hmarks).continuous) M.cohomologyClass :=
  relativeCohomology.evalPath_map _ _ h₀ h₁ γ _

end DecoratedCobordism

end CGP
