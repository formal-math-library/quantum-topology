/-
The orientation of the components of an extended surface.
-/
import Canon.Lemmas.ComplementaryLemmas.PositiveCharts.Connected

/-!
# The orientation of the components of a surface

An isotopy of triangles cannot leave a component of a surface. As all positive charts of a connected
surface are isotopic, a homeomorphism of surfaces that preserves the orientation also preserves the
orientations of the components.

## Main results

* `ComplementaryLemmas.PositiveCharts.isOrientationPreserving_of_comp`: the restriction of a homeomorphism
  to a component preserves the orientation.
-/

open ExtendedSurface Geometry Set Topology

noncomputable section

namespace ComplementaryLemmas.PositiveCharts

/-- A chain of isotopies that starts in an open and closed part of a space stays in this part. -/
theorem exists_lift {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {i : C(X, Z)}
    (hi : IsEmbedding i) (hi' : IsClopen (range i)) {c : C(stdPLTriangle, X)}
    {d : C(stdPLTriangle, Z)} (h : Relation.ReflTransGen IsotopicThroughEmbeddings (i.comp c) d) :
    ∃ d', i.comp d' = d ∧ Relation.ReflTransGen IsotopicThroughEmbeddings c d' := by
  induction h with
  | refl => exact ⟨c, rfl, .refl⟩
  | tail _ h ih =>
    obtain ⟨d, rfl, hd⟩ := ih
    obtain ⟨H, hH, h0, h1⟩ := h
    let x₀ : stdPLTriangle := ⟨_, single_mem_stdSimplex ℝ 0⟩
    have : ConnectedSpace stdPLTriangle :=
      isConnected_iff_connectedSpace.1 ((convex_stdSimplex ℝ _).isConnected ⟨_, x₀.2⟩)
    have hr : ∀ q, H q ∈ range i := eq_univ_iff_forall.1 <|
      (isClopen_iff.1 (hi'.preimage H.continuous)).resolve_left
        (nonempty_iff_ne_empty.1 ⟨(0, x₀), d x₀, (h0 x₀).symm⟩)
    choose G hG using hr
    have hGc : Continuous G := hi.continuous_iff.2 (H.continuous.congr fun q => (hG q).symm)
    refine ⟨⟨fun x => G (1, x), hGc.comp (Continuous.prodMk_right 1)⟩,
      ContinuousMap.ext fun x => (hG _).trans (h1 x), hd.tail ⟨⟨G, hGc⟩, fun t =>
        .of_comp (hGc.comp (Continuous.prodMk_right t)) i.continuous ?_, fun x =>
        hi.injective ((hG _).trans (h0 x)), fun _ => rfl⟩⟩
    convert hH t using 1
    exact funext fun x => hG _

/-- A surface that is not empty has a positive chart. -/
theorem exists_isPositiveChart {Y : ExtendedSurface} (y : Y.carrier) :
    ∃ c, Y.IsPositiveChart c := by
  obtain ⟨u, hu, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (Y.pl.homeo.symm y).2
  obtain ⟨t, ht, -, h3⟩ := exists_triangle hu
  obtain ⟨v, hv, -⟩ := exists_pos ht h3
  obtain ⟨c, hc⟩ := exists_isChart (isOrderedFace_of_pos hv)
  exact ⟨c, v, hv, hc⟩

/-- A homeomorphism of surfaces that preserves the orientation and carries a component to a
component preserves the orientation of these components. -/
theorem isOrientationPreserving_of_comp {X X' Z Z' : ExtendedSurface} [ConnectedSpace X'.carrier]
    {i : C(X.carrier, Z.carrier)} (hi : IsOrientationPreserving X Z i)
    {i' : C(X'.carrier, Z'.carrier)} (hi' : IsOrientationPreserving X' Z' i') (he : IsEmbedding i')
    (hr : IsClopen (range i')) (k : Homeo Z Z') {g : C(X.carrier, X'.carrier)}
    (hg : ∀ x, i' (g x) = k.toHomeomorph (i x)) : IsOrientationPreserving X X' g := by
  have hk := k.isOrientationPreserving
  unfold IsOrientationPreserving at *
  intro c hc
  obtain ⟨c₁, hc₁, h₁⟩ := hi c hc
  obtain ⟨c₂, hc₂, h₂⟩ := hk c₁ hc₁
  have h : Relation.ReflTransGen IsotopicThroughEmbeddings (i'.comp (g.comp c)) c₂ := by
    refine .trans ?_ h₂
    let K : C(Z.carrier, Z'.carrier) := ⟨k.toHomeomorph, k.toHomeomorph.continuous⟩
    rw [show i'.comp (g.comp c) = K.comp (i.comp c) from ContinuousMap.ext fun x => hg _]
    exact Relation.ReflTransGen.lift K.comp (fun a b ⟨H, hH, h0, h1⟩ => ⟨K.comp H,
      fun t => k.toHomeomorph.isEmbedding.comp (hH t), fun x => congrArg K (h0 x),
      fun x => congrArg K (h1 x)⟩) _ _ h₁
  obtain ⟨c₃, hc₃⟩ := exists_isPositiveChart (Classical.arbitrary X'.carrier)
  obtain ⟨c₄, hc₄, h₄⟩ := hi' c₃ hc₃
  obtain ⟨d₂, rfl, -⟩ := exists_lift he hr h
  obtain ⟨d₄, rfl, h₄'⟩ := exists_lift he hr h₄
  let x₀ : stdPLTriangle := ⟨_, single_mem_stdSimplex ℝ 0⟩
  obtain ⟨d, hd, h'⟩ := exists_lift he hr (h.trans (isotopic_of_isPreconnected hc₂ hc₄
    (isPreconnected_range i'.continuous) ⟨_, ⟨d₂ x₀, rfl⟩, x₀, rfl⟩ ⟨_, ⟨d₄ x₀, rfl⟩, x₀, rfl⟩))
  obtain rfl : d = d₄ := ContinuousMap.ext fun x => he.injective (DFunLike.congr_fun hd x)
  exact ⟨c₃, hc₃, h'.trans (isotopic_symm h₄')⟩

end ComplementaryLemmas.PositiveCharts
