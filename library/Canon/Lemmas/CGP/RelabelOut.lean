/-
Relabelling the outgoing end of a decorated cobordism along a diffeomorphism of decorated
surfaces.
-/
import Canon.Lemmas.CGP.RelabelIn

/-!
# Relabelling the outgoing end of a decorated cobordism

The counterpart of `CGP.DecoratedCobordism.relabelIn` for the outgoing end: a diffeomorphism `f`
from the surface of `S₀` to that of `S'` which carries the decoration turns a decorated
cobordism from `S` to `S'` into one from `S` to `S₀`.

## Main definitions

* `CGP.DecoratedCobordism.relabelOut M f hf hmarks hbase hclass`: the relabelled cobordism.

## Main results

* `CGP.DecoratedCobordism.relabelOut_relabelOut`, `CGP.DecoratedCobordism.relabelOut_refl`:
  relabellings compose, and relabelling along the identity does nothing.
* `CGP.DecoratedCobordism.relabelOut_eq_self`, `CGP.DecoratedCobordism.relabelIn_eq_self`: the
  same for a diffeomorphism which is the identity.
* `CGP.DecoratedCobordism.relabelIn_relabelIn`: relabellings of the incoming end compose.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

namespace DecoratedCobordism

variable {S S' S₀ : DecoratedSurface r} (M : DecoratedCobordism S S')
  (f : S₀.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
  (hf : S₀.surface.orientation.Preserves S'.surface.orientation f)

/-- Every upper end of the graph is a product end over a marked point of `S₀`, for the
outgoing collar read through `f`. -/
theorem top_end_relabelOut (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks) :
    ∀ a ∈ M.graph.top.pts, ∃ p ∈ S₀.marks, ∃ h,
      IsProductEnd (M.toBordismB.relabelOut f.symm (preserves_symm f hf)).outCollar M.graph.nhd
        (M.graph.chart h) true a
        p := by
  intro a ha
  obtain ⟨p', hp', h, hend⟩ := M.graph.top_end a ha
  rw [← hmarks] at hp'
  obtain ⟨p, hp, rfl⟩ := hp'
  exact ⟨p, hp, h, hend.relabel f⟩

/-- Over every marked point of `S₀` there is a upper end of the graph, a product end for the
outgoing collar read through `f`. -/
theorem marks_top_relabelOut (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks) :
    ∀ p ∈ S₀.marks, ∃ a ∈ M.graph.top.pts, ∃ h,
      IsProductEnd (M.toBordismB.relabelOut f.symm (preserves_symm f hf)).outCollar M.graph.nhd
        (M.graph.chart h) true a
        p := by
  intro p hp
  obtain ⟨a, ha, h, hend⟩ :=
    M.graph.marks_top (MarkedPoint.map f p) (hmarks ▸ mem_image_of_mem _ hp)
  exact ⟨a, ha, h, hend.relabel f⟩

/-- The graph of a decorated cobordism, as a graph in the bordism whose outgoing end is read
through a diffeomorphism `f` which carries the marked points onto the marked points: the same
drawing and the same embedding. -/
def relabelOutGraph (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks) :
    CobordismGraph (S := S) (S' := S₀) (M.toBordismB.relabelOut f.symm (preserves_symm f hf)) where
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
  bottom_end := M.graph.bottom_end
  marks_bottom := M.graph.marks_bottom
  top_end := M.top_end_relabelOut f hf hmarks
  marks_top := M.marks_top_relabelOut f hf hmarks

/-- The relabelled graph has the points of the graph. -/
theorem support_relabelOutGraph (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks) :
    (M.relabelOutGraph f hf hmarks).support = M.graph.support := by
  have h : (M.toBordismB.relabelOut f.symm (preserves_symm f hf)).outEnd ''
      (MarkedPoint.pt '' S₀.marks) = M.toBordismB.outEnd '' (MarkedPoint.pt '' S'.marks) := by
    rw [← hmarks, MarkedPoint.pt_image_map]
    simp only [image_image]
    rfl
  unfold CobordismGraph.support
  rw [h]
  rfl

/-! ### The class and the decorated cobordism -/

/-- The complement of the relabelled graph, mapped identically to the complement of the
graph. -/
def relabelOutCompl (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks) :
    C(↥((M.relabelOutGraph f hf hmarks).support)ᶜ, ↥(M.graph.support)ᶜ) :=
  ⟨fun y => ⟨y.1, fun h => y.2 ((M.support_relabelOutGraph f hf hmarks).ge h)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The base points of the relabelled graph are base points of the graph. -/
theorem mapsTo_relabelOutCompl (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S'.base) :
    MapsTo (M.relabelOutCompl f hf hmarks) (M.relabelOutGraph f hf hmarks).basePoints
      M.graph.basePoints := by
  rintro y (h | ⟨_, ⟨i, rfl⟩, hx⟩)
  · exact Or.inl h
  · obtain ⟨j, hj⟩ := hbase i
    exact Or.inr ⟨S'.base j, ⟨j, rfl⟩, by rw [hj]; exact hx⟩

/-- The class of the relabelled cobordism restricts to the class of `S` on the incoming
end. -/
theorem restrict_in_relabelOut (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S'.base) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (M.toBordismB.relabelOut f.symm (preserves_symm f hf)).inEnd S.cohomologyClass
      (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (M.relabelOutCompl f hf hmarks) (M.mapsTo_relabelOutCompl f hf hmarks hbase)
        M.cohomologyClass) := by
  obtain ⟨fi, hfi, hvali, hmapi⟩ := M.restrict_in
  let fi' : C(↥(MarkedPoint.pt '' S.marks)ᶜ, ↥((M.relabelOutGraph f hf hmarks).support)ᶜ) :=
    ⟨fun z => ⟨(fi z).1, fun h => (fi z).2 ((M.support_relabelOutGraph f hf hmarks).le h)⟩,
      (continuous_subtype_val.comp fi.continuous).subtype_mk _⟩
  have hfi' : MapsTo fi' (Subtype.val ⁻¹' range S.base)
      (M.relabelOutGraph f hf hmarks).basePoints :=
    fun z hz => Or.inl ⟨z.1, hz, (hvali z).symm⟩
  have hcomp : (M.relabelOutCompl f hf hmarks).comp fi' = fi :=
    ContinuousMap.ext fun z => Subtype.ext rfl
  refine ⟨fi', hfi', hvali, ?_⟩
  rw [relativeCohomology.map_map ℤ _ 1 (M.relabelOutCompl f hf hmarks) fi'
      (M.mapsTo_relabelOutCompl f hf hmarks hbase) hfi' M.cohomologyClass
      ((M.mapsTo_relabelOutCompl f hf hmarks hbase).comp hfi'),
    relativeCohomology.map_congr ℤ _ 1 _ hfi hcomp, hmapi]

/-- The class of the relabelled cobordism restricts to the class of `S₀` on the outgoing
end. -/
theorem restrict_out_relabelOut (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S'.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S₀.cohomologyClass S'.cohomologyClass) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (M.toBordismB.relabelOut f.symm (preserves_symm f hf)).outEnd S₀.cohomologyClass
      (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (M.relabelOutCompl f hf hmarks) (M.mapsTo_relabelOutCompl f hf hmarks hbase)
        M.cohomologyClass) := by
  obtain ⟨fc, hfc, hvalc, hmapc⟩ := hclass
  obtain ⟨fo, hfo, hvalo, hmapo⟩ := M.restrict_out
  have hval : ∀ z, ((fo (fc z)).1 : M.toBordismB.carrier) =
      (M.toBordismB.relabelOut f.symm (preserves_symm f hf)).outEnd z.1 := fun z => by
    rw [hvalo, hvalc]
    rfl
  let fo' : C(↥(MarkedPoint.pt '' S₀.marks)ᶜ, ↥((M.relabelOutGraph f hf hmarks).support)ᶜ) :=
    ⟨fun z => ⟨(fo (fc z)).1, fun h =>
        (fo (fc z)).2 ((M.support_relabelOutGraph f hf hmarks).le h)⟩,
      (continuous_subtype_val.comp (fo.continuous.comp fc.continuous)).subtype_mk _⟩
  have hfo' : MapsTo fo' (Subtype.val ⁻¹' range S₀.base)
      (M.relabelOutGraph f hf hmarks).basePoints :=
    fun z hz => Or.inr ⟨z.1, hz, (hval z).symm⟩
  have hcomp : (M.relabelOutCompl f hf hmarks).comp fo' = fo.comp fc :=
    ContinuousMap.ext fun z => Subtype.ext rfl
  have hfoc : MapsTo (fo.comp fc) (Subtype.val ⁻¹' range S₀.base) M.graph.basePoints :=
    fun z hz => hfo (hfc hz)
  refine ⟨fo', hfo', hval, ?_⟩
  rw [relativeCohomology.map_map ℤ _ 1 (M.relabelOutCompl f hf hmarks) fo'
      (M.mapsTo_relabelOutCompl f hf hmarks hbase) hfo' M.cohomologyClass
      ((M.mapsTo_relabelOutCompl f hf hmarks hbase).comp hfo'),
    relativeCohomology.map_congr ℤ _ 1 _ hfoc hcomp,
    ← relativeCohomology.map_map ℤ _ 1 fo fc hfo hfc M.cohomologyClass, hmapo, hmapc]

/-- A loop in the complement of the graph is a loop in the complement of the relabelled graph,
on which the class of the relabelled cobordism has the value of the class of `M`. -/
theorem exists_loop_relabelOut (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S'.base) (y : ↥(M.graph.support)ᶜ) (γ : Path y y) :
    ∃ (y' : ↥((M.relabelOutGraph f hf hmarks).support)ᶜ) (γ' : Path y' y'),
      (y'.1 : M.toBordismB.carrier) = y.1 ∧ (∀ t, ((γ' t).1 : M.toBordismB.carrier) = (γ t).1) ∧
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ'
          (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
            (M.relabelOutCompl f hf hmarks) (M.mapsTo_relabelOutCompl f hf hmarks hbase)
            M.cohomologyClass) =
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          M.cohomologyClass := by
  have hsub : ∀ w : M.toBordismB.carrier, w ∉ M.graph.support →
      w ∉ (M.relabelOutGraph f hf hmarks).support :=
    fun w hw h => hw ((M.support_relabelOutGraph f hf hmarks).le h)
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
theorem compatible_relabelOut (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S'.base)
    (ρ : Fin (M.relabelOutGraph f hf hmarks).diagram.graph.ribbons) :
    ∃ (h : (M.relabelOutGraph f hf hmarks).nhd.Nonempty) (p u v : ℝ × ℝ × ℝ)
      (y : ↥((M.relabelOutGraph f hf hmarks).support)ᶜ) (γ : Path y y),
      (M.relabelOutGraph f hf hmarks).diagram.IsMeridianDisc ρ p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
        p + a • u + b • v ∈ (M.relabelOutGraph f hf hmarks).nhd) ∧
      (∀ t : unitInterval, (γ t : (M.toBordismB.relabelOut f.symm (preserves_symm f hf)).carrier) =
        (M.relabelOutGraph f hf hmarks).chart h
          (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
            (M.relabelOutCompl f hf hmarks) (M.mapsTo_relabelOutCompl f hf hmarks hbase)
            M.cohomologyClass))
        ((M.relabelOutGraph f hf hmarks).diagram.colouring.ribbon ρ) := by
  obtain ⟨h, p, u, v, y, γ, hdisc, hnhd, hγ, hdeg⟩ := M.compatible ρ
  obtain ⟨y', γ', -, hγ', hev⟩ := M.exists_loop_relabelOut f hf hmarks hbase y γ
  refine ⟨h, p, u, v, y', γ', hdisc, hnhd, fun t => (hγ' t).trans (hγ t), ?_⟩
  rw [hev]
  exact hdeg

/-- The components of the relabelled cobordism that do not meet its incoming end are
admissible. -/
theorem admissible_relabelOut (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S'.base)
    (x : (M.toBordismB.relabelOut f.symm (preserves_symm f hf)).carrier)
    (hx : Disjoint (connectedComponent x)
      (range (M.toBordismB.relabelOut f.symm (preserves_symm f hf)).inEnd)) :
    (∃ (y : ↥((M.relabelOutGraph f hf hmarks).support)ᶜ) (γ : Path y y),
        (y : (M.toBordismB.relabelOut f.symm (preserves_symm f hf)).carrier) ∈
          connectedComponent x ∧
        ∀ n : ℤ, relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
            (M.relabelOutCompl f hf hmarks) (M.mapsTo_relabelOutCompl f hf hmarks hbase)
            M.cohomologyClass) ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ (h : (M.relabelOutGraph f hf hmarks).nhd.Nonempty)
        (ρ : Fin (M.relabelOutGraph f hf hmarks).diagram.graph.ribbons) (s : ℝ),
        s ∈ Ioo (0 : ℝ) 1 ∧
        (M.relabelOutGraph f hf hmarks).chart h
          ((M.relabelOutGraph f hf hmarks).diagram.strand ρ s) ∈ connectedComponent x ∧
        CategoryTheory.Projective
          ((M.relabelOutGraph f hf hmarks).diagram.colouring.ribbon ρ) := by
  rcases M.admissible x hx with ⟨y, γ, hy, hne⟩ | ⟨h, ρ, s, hs, hmem, hproj⟩
  · obtain ⟨y', γ', hy', -, hev⟩ := M.exists_loop_relabelOut f hf hmarks hbase y γ
    refine Or.inl ⟨y', γ', ?_, fun n => ?_⟩
    · rw [hy']
      exact hy
    · rw [hev]
      exact hne n
  · exact Or.inr ⟨h, ρ, s, hs, hmem, hproj⟩

/-- The decorated cobordism `M` from `S` to `S'` with its outgoing end read through a
diffeomorphism `f` from the surface of `S₀` to that of `S'`, which preserves orientation,
carries the marked points onto the marked points and the base points to base points, and pulls
the class of `S'` back to the class of `S₀`: a decorated cobordism from `S` to `S₀` with the
manifold, the graph, the class and the weight of `M`. -/
def relabelOut (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S'.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S₀.cohomologyClass S'.cohomologyClass) : DecoratedCobordism S S₀ where
  toBordismB := M.toBordismB.relabelOut f.symm (preserves_symm f hf)
  graph := M.relabelOutGraph f hf hmarks
  cohomologyClass := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (M.relabelOutCompl f hf hmarks) (M.mapsTo_relabelOutCompl f hf hmarks hbase) M.cohomologyClass
  restrict_in := M.restrict_in_relabelOut f hf hmarks hbase
  restrict_out := M.restrict_out_relabelOut f hf hmarks hbase hclass
  compatible := M.compatible_relabelOut f hf hmarks hbase
  weight := M.weight
  admissible := M.admissible_relabelOut f hf hmarks hbase

/-- Relabelling the outgoing end twice is relabelling it along the composite. -/
theorem relabelOut_relabelOut (hmarks : MarkedPoint.map f '' S₀.marks = S'.marks)
    (hbase : ∀ i, f (S₀.base i) ∈ range S'.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S₀.cohomologyClass S'.cohomologyClass)
    {S₁ : DecoratedSurface r} (g : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₀.surface.carrier)
    (hg : S₁.surface.orientation.Preserves S₀.surface.orientation g)
    (hgmarks : MarkedPoint.map g '' S₁.marks = S₀.marks)
    (hgbase : ∀ i, g (S₁.base i) ∈ range S₀.base)
    (hgclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 g
      S₁.cohomologyClass S₀.cohomologyClass)
    (hgf : S₁.surface.orientation.Preserves S'.surface.orientation (g.trans f))
    (hgfmarks : MarkedPoint.map (g.trans f) '' S₁.marks = S'.marks)
    (hgfbase : ∀ i, (g.trans f) (S₁.base i) ∈ range S'.base)
    (hgfclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (g.trans f) S₁.cohomologyClass S'.cohomologyClass) :
    (M.relabelOut f hf hmarks hbase hclass).relabelOut g hg hgmarks hgbase hgclass =
      M.relabelOut (g.trans f) hgf hgfmarks hgfbase hgfclass := by
  unfold relabelOut
  congr 1
  exact relativeCohomology.map_map ℤ _ 1 _ _ _ _ M.cohomologyClass _

/-- Relabelling the outgoing end along the identity does nothing. -/
theorem relabelOut_refl (h : S'.surface.orientation.Preserves S'.surface.orientation
      (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞))
    (hmarks : MarkedPoint.map (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞) '' S'.marks = S'.marks)
    (hbase : ∀ i, (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞) (S'.base i) ∈ range S'.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞) S'.cohomologyClass S'.cohomologyClass) :
    M.relabelOut (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞) h hmarks hbase hclass = M := by
  cases M
  unfold relabelOut
  congr 1
  exact LinearMap.congr_fun (relativeCohomology.map_id ℤ _ _ 1 fun _ hy => hy) _

/-- Relabelling the outgoing end along a diffeomorphism which is the identity does nothing. -/
theorem relabelOut_eq_self {e : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    (he : e = Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞)
    (h : S'.surface.orientation.Preserves S'.surface.orientation e)
    (hmarks : MarkedPoint.map e '' S'.marks = S'.marks)
    (hbase : ∀ i, e (S'.base i) ∈ range S'.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      S'.cohomologyClass S'.cohomologyClass) :
    M.relabelOut e h hmarks hbase hclass = M := by
  subst he
  exact M.relabelOut_refl h hmarks hbase hclass

/-- Relabelling the incoming end twice is relabelling it along the composite. -/
theorem relabelIn_relabelIn {T : DecoratedSurface r}
    (e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (he : T.surface.orientation.Preserves S.surface.orientation e)
    (hmarks : MarkedPoint.map e '' T.marks = S.marks)
    (hbase : ∀ i, e (T.base i) ∈ range S.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      T.cohomologyClass S.cohomologyClass)
    {S₁ : DecoratedSurface r} (g : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hg : S₁.surface.orientation.Preserves T.surface.orientation g)
    (hgmarks : MarkedPoint.map g '' S₁.marks = T.marks)
    (hgbase : ∀ i, g (S₁.base i) ∈ range T.base)
    (hgclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 g
      S₁.cohomologyClass T.cohomologyClass)
    (hge : S₁.surface.orientation.Preserves S.surface.orientation (g.trans e))
    (hgemarks : MarkedPoint.map (g.trans e) '' S₁.marks = S.marks)
    (hgebase : ∀ i, (g.trans e) (S₁.base i) ∈ range S.base)
    (hgeclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (g.trans e) S₁.cohomologyClass S.cohomologyClass) :
    (M.relabelIn e he hmarks hbase hclass).relabelIn g hg hgmarks hgbase hgclass =
      M.relabelIn (g.trans e) hge hgemarks hgebase hgeclass := by
  unfold relabelIn
  congr 1
  exact relativeCohomology.map_map ℤ _ 1 _ _ _ _ M.cohomologyClass _

/-- Relabelling the incoming end along a diffeomorphism which is the identity does nothing. -/
theorem relabelIn_eq_self {e : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (he : e = Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
    (h : S.surface.orientation.Preserves S.surface.orientation e)
    (hmarks : MarkedPoint.map e '' S.marks = S.marks)
    (hbase : ∀ i, e (S.base i) ∈ range S.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      S.cohomologyClass S.cohomologyClass) :
    M.relabelIn e h hmarks hbase hclass = M := by
  subst he
  cases M
  unfold relabelIn
  congr 1
  exact LinearMap.congr_fun (relativeCohomology.map_id ℤ _ _ 1 fun _ hy => hy) _

end DecoratedCobordism

end CGP
