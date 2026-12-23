import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.GluingClasses

/-!
# Grassmannians of open subschemes

Let `j : X' ⟶ X` be an open immersion of separated schemes over `k`.  A point of the
Beilinson–Drinfeld Grassmannian of `X` whose coordinates lie in `X'` is the same as a point of the
Grassmannian of `X'`: the torsor is trivialised away from graphs that lie in `X' × T`.

## Main results

* `BeilinsonDrinfeldGrassmannian.restrict_bijective`: restriction to `X' × T` is bijective on the
  classes of trivialised torsors.
* `BeilinsonDrinfeldGrassmannian.existsUnique_restrict_eq`: each point of the Grassmannian of `X'`
  is the restriction of exactly one point over its image.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace BeilinsonDrinfeldGrassmannian

open AlgebraicGeometry AlgebraicGeometry.BeilinsonDrinfeld

variable {k : CommRingCat.{u}} {X X' : Over (Spec k)} {I : Type u} [Finite I] {T : Over (Spec k)}

/-- The image of a tuple under a map, coordinate by coordinate. -/
abbrev imageTuple (j : X' ⟶ X) (x : T ⟶ power X' I) : T ⟶ power X I :=
  tuple fun i => coord x i ≫ j

/-- The graph of the image of a point is the image of its graph. -/
theorem graph_comp_whiskerRight (j : X' ⟶ X) (y : T ⟶ X') :
    graph (y ≫ j) = graph y ≫ j ▷ T := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [graph]

variable (j : X' ⟶ X) [IsOpenImmersion j.left]

instance : IsOpenImmersion (j ▷ T).left := by
  have h : IsPullback (j ▷ T) (fst X' T) (fst X T) j := by
    have e : lift (fst X' T ≫ j) (snd X' T) = j ▷ T :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    exact e ▸ isPullback_map_fst j T
  exact MorphismProperty.of_isPullback (h.map (Over.forget _)).flip ‹_›

/-- A point of `X' × T` lies on the graph of a point of `X'` if its image lies on the graph of the
image. -/
theorem mem_range_graph_iff (y : T ⟶ X') (z : (X' ⊗ T).left) :
    (j ▷ T).left z ∈ Set.range (graph (y ≫ j)).left ↔ z ∈ Set.range (graph y).left := by
  rw [graph_comp_whiskerRight]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, (j ▷ T).left.isOpenEmbedding.injective ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩

variable [IsSeparated X.hom] [IsSeparated X'.hom]

/-- The complement of the graphs of a tuple of points of `X'` is the part in `X' × T` of the
complement of the graphs of its image. -/
theorem preimage_offGraphs_imageTuple (x : T ⟶ power X' I) :
    (j ▷ T).left ⁻¹ᵁ offGraphs (imageTuple j x) = offGraphs x := by
  ext z
  change (j ▷ T).left z ∈ offGraphs (imageTuple j x) ↔ z ∈ offGraphs x
  simp only [mem_offGraphs, coord_tuple, mem_range_graph_iff]

variable {G : Over (Spec k)} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- **Restriction to an open subscheme that contains the coordinates is bijective** on the classes
of torsors trivialised away from the graphs. -/
theorem restrict_bijective (x : T ⟶ power X' I) :
    Function.Bijective
      fun c : TrivialisedTorsor.Class G (openInclusion (offGraphs (imageTuple j x))) =>
        c.pullbackOpen (j ▷ T) (preimage_offGraphs_imageTuple j x).ge := by
  have : IsOpenImmersion (openInclusion (offGraphs x)).left :=
    inferInstanceAs (IsOpenImmersion (offGraphs x).ι)
  have : IsOpenImmersion (openInclusion (offGraphs (imageTuple j x))).left :=
    inferInstanceAs (IsOpenImmersion (offGraphs (imageTuple j x)).ι)
  refine pullback_bijective (isPullback_of_preimage (openRestriction_comp_inclusion _ _).symm
    fun z y hy => ⟨⟨z, ?_⟩, rfl⟩) ⟨inferInstance, inferInstance, fun w => ?_⟩
  · rw [← preimage_offGraphs_imageTuple j]
    exact (congrArg (· ∈ offGraphs (imageTuple j x)) hy).mp y.2
  · by_cases hw : w ∈ offGraphs (imageTuple j x)
    · exact .inr ⟨⟨w, hw⟩, rfl⟩
    · rw [mem_offGraphs] at hw
      push Not at hw
      obtain ⟨i, t, ht⟩ := hw
      rw [coord_tuple, graph_comp_whiskerRight] at ht
      exact .inl ⟨(graph (coord x i)).left t, ht⟩

/-- **Open base change.** Each point of the Grassmannian of an open subscheme `X'` is the
restriction to `X' × T` of exactly one point of the Grassmannian of `X` over its image. -/
theorem existsUnique_restrict_eq (b : Point X' G I T) :
    ∃! a : Point X G I T, a.x = imageTuple j b.x ∧
      ∃ h : offGraphs b.x ≤ (j ▷ T).left ⁻¹ᵁ offGraphs a.x,
        a.cls.pullbackOpen (j ▷ T) h = b.cls := by
  obtain ⟨c, hc, hu⟩ := (restrict_bijective j b.x).existsUnique b.cls
  refine ⟨⟨_, c⟩, ⟨rfl, _, hc⟩, ?_⟩
  rintro ⟨x, d⟩ ⟨hx, h, hd⟩
  obtain rfl : x = imageTuple j b.x := hx
  exact congrArg (Point.mk _) (hu d hd)

end BeilinsonDrinfeldGrassmannian
