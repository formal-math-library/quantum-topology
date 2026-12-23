import Canon.CobordismLow.DimensionOne.Proofs.Open.Crossings

/-!
# Labels of crossings, and crossings of reindexed families

Each crossing lies in exactly one labelled part, the same along each section.  The crossings of a
reindexed family with the centre of an interval are the crossings of the family with the centre of
the interval it comes from whose label is kept, with the same signs, and the sections correspond.

## Main definitions

* `CobordismLow.DimensionOne.crossingLabel`: the label of a crossing.
* `CobordismLow.DimensionOne.reindexCrossing`: the crossing of the family under a crossing of a
  reindexed family.
-/

open CategoryTheory Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}

section Label

variable (σ : BordismFamily 1 m k a.len) {j : Fin (k 0 + 1)}

/-- The label of a crossing. -/
noncomputable def crossingLabel (p : crossings σ j) : Fin m :=
  Classical.choose (mem_iUnion.1 p.2.1)

/-- A crossing lies in the part of its label. -/
theorem mem_part_crossingLabel (p : crossings σ j) : p.1 ∈ σ.part (crossingLabel σ p) :=
  Classical.choose_spec (mem_iUnion.1 p.2.1)

/-- A crossing in a part has its label. -/
theorem crossingLabel_eq {p : crossings σ j} {β : Fin m} (h : p.1 ∈ σ.part β) :
    crossingLabel σ p = β :=
  by_contra fun hne => disjoint_left.1 (σ.disjoint hne) (mem_part_crossingLabel σ p) h

/-- The label is locally constant on the crossings. -/
theorem isLocallyConstant_crossingLabel :
    IsLocallyConstant fun p : crossings σ j => crossingLabel σ p := by
  refine (IsLocallyConstant.iff_isOpen_fiber).2 fun β => ?_
  have hc : ∀ γ, IsClosed {p : crossings σ j | crossingLabel σ p = γ} := fun γ => by
    refine isClosed_of_closure_subset fun p hp => crossingLabel_eq σ ?_
    refine (σ.isBordismFamily γ).isClosed p.1 ?_ (σ.isBordismFamily_total.mem_box p.1 p.2.1)
    refine closure_mono (image_subset_iff.2 fun q (hq : crossingLabel σ q = γ) => ?_)
      (image_closure_subset_closure_image continuous_subtype_val ⟨p, hp, rfl⟩)
    exact hq ▸ mem_part_crossingLabel σ q
  have he : {p : crossings σ j | crossingLabel σ p = β} =
      (⋃ γ ∈ {γ | γ ≠ β}, {p : crossings σ j | crossingLabel σ p = γ})ᶜ := by
    ext p
    simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
    exact ⟨fun h γ hγ h' => hγ (h'.symm.trans h), fun h => by_contra fun hne => h _ hne rfl⟩
  change IsOpen {p : crossings σ j | crossingLabel σ p = β}
  rw [he]
  exact ((toFinite _).isClosed_biUnion fun γ _ => hc γ).isOpen_compl

/-- The label is constant along a section of crossings. -/
theorem crossingLabel_section (F : C(Canon.TopologicalSimplex a.len, crossings σ j))
    (s t : Canon.TopologicalSimplex a.len) : crossingLabel σ (F s) = crossingLabel σ (F t) := by
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  exact ((isLocallyConstant_crossingLabel σ).comp_continuous
      F.continuous).apply_eq_of_preconnectedSpace s t

end Label

section Reindex

variable (σ : BordismFamily 1 m k b.len) (φ : Fin m → Option (Fin m'))
  (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) {j : Fin (k' 0 + 1)}

/-- The centre of an interval of a reindexed family is that of the interval it comes from. -/
theorem mid_reindex (j : Fin (k' 0 + 1)) (s : Canon.TopologicalSimplex a.len) :
    ((σ.reindex φ g f).intervals 0).midTime j s =
      (σ.intervals 0).midTime (g 0 j) (Canon.TopologicalSimplex.map f s) :=
  rfl

/-- The crossings of a reindexed family are the crossings of the family whose label is kept. -/
theorem mem_crossings_reindex_iff {p : Point 1 a.len} :
    p ∈ crossings (σ.reindex φ g f) j ↔
      ∃ h : (p.1, Canon.TopologicalSimplex.map f p.2) ∈ crossings σ (g 0 j),
        (φ (crossingLabel σ ⟨_, h⟩)).isSome := by
  constructor
  · rintro ⟨hp, ht⟩
    obtain ⟨β', -, β, hβ, hpβ⟩ := mem_iUnion.1 hp
    have h : (p.1, Canon.TopologicalSimplex.map f p.2) ∈ crossings σ (g 0 j) :=
      ⟨mem_iUnion.2 ⟨β, hpβ⟩, ht.trans (mid_reindex σ φ g f j p.2)⟩
    exact ⟨h, by rw [crossingLabel_eq σ (p := ⟨_, h⟩) hpβ, hβ]; rfl⟩
  · rintro ⟨h, hs⟩
    obtain ⟨β', hβ'⟩ := Option.isSome_iff_exists.1 hs
    refine ⟨mem_iUnion.2 ⟨β', ?_, _, hβ', mem_part_crossingLabel σ ⟨_, h⟩⟩,
      h.2.trans (mid_reindex σ φ g f j p.2).symm⟩
    have he : timeParam p =
        ((fun _ => ((σ.reindex φ g f).intervals 0).midTime j p.2), p.2) :=
      Prod.ext (time_ext (h.2.trans (mid_reindex σ φ g f j p.2).symm)) rfl
    exact he.symm ▸ mid_mem_box (σ.reindex φ g f) j p.2

/-- The crossing of the family under a crossing of a reindexed family. -/
noncomputable def reindexCrossing :
    C(crossings (σ.reindex φ g f) j, crossings σ (g 0 j)) where
  toFun p := ⟨(p.1.1, Canon.TopologicalSimplex.map f p.1.2),
    ((mem_crossings_reindex_iff σ φ g f).1 p.2).1⟩
  continuous_toFun := ((continuous_pull f).comp continuous_subtype_val).subtype_mk _

/-- The label of a crossing of a reindexed family is the image of the label below. -/
theorem crossingLabel_reindex (p : crossings (σ.reindex φ g f) j) :
    φ (crossingLabel σ (reindexCrossing σ φ g f p)) =
      some (crossingLabel (σ.reindex φ g f) p) := by
  obtain ⟨-, β, hβ, hpβ⟩ := mem_part_crossingLabel (σ.reindex φ g f) p
  rw [crossingLabel_eq σ (p := reindexCrossing σ φ g f p) hpβ, hβ]

/-- The section of the family follows the section of the reindexed family. -/
theorem crossingSection_reindex (p : crossings (σ.reindex φ g f) j)
    (s : Canon.TopologicalSimplex a.len) :
    crossingSection σ (g 0 j) (reindexCrossing σ φ g f p) (Canon.TopologicalSimplex.map f s) =
      reindexCrossing σ φ g f (crossingSection (σ.reindex φ g f) j p s) := by
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  refine congrFun ((isCoveringMap_crossings σ (g 0 j)).eq_of_comp_eq
    (g₁ := fun u => crossingSection σ (g 0 j) (reindexCrossing σ φ g f p)
      (Canon.TopologicalSimplex.map f u))
    (g₂ := fun u => reindexCrossing σ φ g f (crossingSection (σ.reindex φ g f) j p u))
    ((crossingSection σ _ _).continuous.comp (Canon.TopologicalSimplex.map f).continuous)
    ((reindexCrossing σ φ g f).continuous.comp (crossingSection _ _ _).continuous)
    (funext fun u => ?_) p.1.2 ?_) s
  · change (crossingSection σ _ _ _).1.2 =
      Canon.TopologicalSimplex.map f (crossingSection (σ.reindex φ g f) j p u).1.2
    rw [crossingSection_param, crossingSection_param]
  · show crossingSection σ _ (reindexCrossing σ φ g f p) _ = _
    rw [crossingSection_self]
    exact crossingSection_self σ (g 0 j) (reindexCrossing σ φ g f p)

end Reindex

end CobordismLow.DimensionOne
