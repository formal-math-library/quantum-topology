/-
Cohomological descent for the open levels of a compactified hypercovering.
-/
import Canon.Lemmas.DeligneWeight.Descent.Variety
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Kernel
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.AugmentedSpace
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Cochain

/-!
# Descent for the open levels of a hypercovering

The levels `U_p` of a compactified hypercovering of a variety map properly to the variety.  So the
cohomology of the variety is that of the total complex of the singular cochains of these levels.

## Main definitions

* `FurtherNotions.CompactifiedHypercovering.openSpace`: the levels `U_p` as a semi-simplicial space.
* `FurtherNotions.CompactifiedHypercovering.openAugmentation`: the map of `U_0` to the variety.

## Main result

* `FurtherNotions.CompactifiedHypercovering.isExactBelow_openAugmentation`
-/

open AlgebraicTopology Module TopologicalSpace Topology

noncomputable section

namespace FurtherNotions.CompactifiedHypercovering

open WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  (H : CompactifiedHypercovering X r)

/-- The levels `U_p` of a hypercovering, as a semi-simplicial space. -/
@[reducible] def openSpace : TruncatedSpace (r + 1) where
  obj := H.openPart
  face := H.openPartFace
  face_face p hp i j hij _ := Subtype.ext (Prod.ext (H.levels.face_face p hp i j hij _) rfl)

/-- The map of the level `U_0` to the variety, as an augmentation. -/
def openAugmentation : H.openSpace.Augmentation M where
  toFun _ := H.openPartMap
  toFun_face _ _ := rfl

/-- The level `U_p` is open in its compactification. -/
theorem isOpenEmbedding_openPart (p : Fin (r + 1)) :
    IsOpenEmbedding fun y : H.openPart p => y.1.1 := by
  have h : IsInducing fun y : H.openPart p => (y.1.1, H.toBase p y.1.1) := by
    have := (IsInducing.id.prodMap OnePoint.isOpenEmbedding_coe.isInducing).comp
      (IsInducing.subtypeVal (t := {y : (H.levels.obj p).points × M | H.toBase p y.1 = y.2}))
    convert this using 2 with y
    exact Prod.ext rfl y.2
  refine .mk ⟨.of_comp (by fun_prop) (continuous_id.prodMk (H.continuous_toBase p)) h, ?_⟩ ?_
  · exact fun y z hyz => Subtype.ext (Prod.ext hyz (OnePoint.coe_injective
      (y.2.symm.trans ((congrArg _ hyz).trans z.2))))
  · convert OnePoint.isOpenEmbedding_coe.isOpen_range.preimage (H.continuous_toBase p) using 1
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨y.1.2, y.2.symm.trans (congrArg _ hy)⟩,
      fun ⟨m, hm⟩ => ⟨⟨(x, m), hm.symm⟩, rfl⟩⟩

/-- The level `U_p` maps properly to the variety. -/
theorem isProperMap_openPart (p : Fin (r + 1)) : IsProperMap fun y : H.openPart p => y.1.2 := by
  have := X.t2Space
  have := X.weaklyLocallyCompactSpace
  have := (H.levels.obj p).isZariskiClosed.compactSpace
  have h : IsClosed {y : (H.levels.obj p).points × M | H.toBase p y.1 = y.2} :=
    isClosed_eq ((H.continuous_toBase p).comp continuous_fst)
      (OnePoint.continuous_coe.comp continuous_snd)
  exact isProperMap_snd_of_compactSpace.comp h.isProperMap_subtypeVal

/-- The levels above the variety are embedded as open subsets of real algebraic sets. -/
theorem exists_isOpenEmbedding_level (p : ℕ) :
    ∃ (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℝ)) (φ : H.openAugmentation.level (p + 1) →
      {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0}), IsOpenEmbedding φ := by
  by_cases h : p < r + 1
  · obtain ⟨n, P, -, ⟨e⟩⟩ :=
      (H.levels.obj ⟨p, h⟩).isZariskiClosed.exists_homeomorph_zeroSet (finBasis ℂ _)
    exact ⟨n, P, _, e.isOpenEmbedding.comp ((H.isOpenEmbedding_openPart ⟨p, h⟩).comp
      (H.openAugmentation.levelHomeo p h).isOpenEmbedding)⟩
  · have : IsEmpty (H.openAugmentation.level (p + 1)) := ⟨fun x => h x.1.down⟩
    exact ⟨0, ∅, fun x => isEmptyElim x, .of_isEmpty _⟩

/-- The maps of the augmented levels to the variety. -/
theorem baseMap_incl (p : ℕ) (hp : p < r + 1) (y : H.openPart ⟨p, hp⟩) :
    baseMap H.openAugmentation.face (p + 1) (H.openAugmentation.incl p hp y) = y.1.2 := by
  induction p with
  | zero => rfl
  | succ p ih => exact ih (Nat.lt_of_succ_lt hp) (H.openPartFace p hp 0 y)

/-- The levels of the augmented space are metrizable. -/
theorem metrizableSpace_level (p : ℕ) : MetrizableSpace (H.openAugmentation.level p) := by
  rcases p with _ | p
  · exact X.metrizableSpace
  obtain ⟨n, P, φ, hφ⟩ := H.exists_isOpenEmbedding_level p
  exact hφ.isEmbedding.metrizableSpace

/-- The levels of the augmented space have small cones. -/
theorem nonempty_smallCones_level (p : ℕ) :
    Nonempty (SmallCones (Set.univ : Set (H.openAugmentation.level p))) := by
  rcases p with _ | p
  · exact X.nonempty_smallCones
  obtain ⟨n, P, φ, hφ⟩ := H.exists_isOpenEmbedding_level p
  exact nonempty_smallCones_of_isOpenEmbedding hφ

/-- The maps of the augmented levels to the variety are proper. -/
theorem isProperMap_baseMap (p : ℕ) : IsProperMap (baseMap H.openAugmentation.face p) := by
  have : T2Space (H.openAugmentation.level 0) := X.t2Space
  rcases p with _ | p
  · exact isProperMap_id
  by_cases h : p < r + 1
  · have h1 : (fun y : H.openPart ⟨p, h⟩ => y.1.2) ∘ H.openAugmentation.levelHomeo p h =
        baseMap H.openAugmentation.face (p + 1) :=
      funext fun x : H.openAugmentation.level (p + 1) => (H.baseMap_incl p h x.2).symm
    exact h1 ▸ (H.isProperMap_openPart ⟨p, h⟩).comp
      (H.openAugmentation.levelHomeo p h).isProperMap
  · have : IsEmpty (H.openAugmentation.level (p + 1)) := ⟨fun x => h x.1.down⟩
    exact (ContinuousMap.continuous _).isProperMap

/-- The faces of the augmented levels are proper. -/
theorem isProperMap_face (p : ℕ) (i : Fin (p + 1)) : IsProperMap (H.openAugmentation.face p i) := by
  have := H.metrizableSpace_level p
  refine isProperMap_of_comp_of_t2 (ContinuousMap.continuous _)
    (baseMap H.openAugmentation.face p).continuous ?_
  convert H.isProperMap_baseMap (p + 1) using 1
  exact funext fun x => baseMap_face H.openAugmentation.face_face p i x

/-- Matching points of the augmented levels are the faces of a point. -/
theorem exists_face_openAugmentation_eq : ∀ p < r + 1, ∀ y,
    Filling.IsMatching (fun p i => H.openAugmentation.face p i) p y →
      ∃ t, ∀ i, H.openAugmentation.face p i t = y i := by
  intro p hp y hy
  rcases p with _ | p
  · obtain ⟨x, hx⟩ := H.exists_toBase_eq (y 0)
    exact ⟨H.openAugmentation.incl 0 hp ⟨(x, y 0), hx⟩, fun i => congrArg y (by omega)⟩
  -- the points of the compactification
  have hx : ∃ x, ∀ i, H.levels.face p hp i x = (y i).2.1.1 := by
    rcases p with _ | p
    · refine H.exists_face_zero_eq hp (fun i => (y i).2.1.1) ?_ ?_
      · exact (y 0).2.2.trans ((congrArg _ (hy 0 0 le_rfl).symm).trans (y 1).2.2.symm)
      · exact (y 0).2.2 ▸ OnePoint.coe_ne_infty _
    · refine H.exists_face_succ_eq p hp (fun i => (y i).2.1.1) (fun i j hij => ?_) ?_
      · exact congrArg (fun z => (H.openAugmentation.proj p _ z).1.1) (hy i j hij)
      · exact (y 0).2.2 ▸ OnePoint.coe_ne_infty _
  obtain ⟨x, hx⟩ := hx
  refine ⟨H.openAugmentation.incl (p + 1) hp ⟨(x, (y 0).2.1.2), ?_⟩, fun i => ?_⟩
  · rw [← H.toBase_face p hp 0, hx]
    exact (y 0).2.2
  · exact congrArg (H.openAugmentation.incl p _) ((H.isOpenEmbedding_openPart _).injective (hx i))

/-- **Descent.**  The singular cochains of a variety and of the levels `U_p` of a hypercovering are
exact. -/
theorem isExactBelow_openAugmentation (k : Type) [CommRing k] (A : Type) [AddCommGroup A]
    [Module k A] : (augmentedCochains H.openAugmentation.face_face k A).IsExactBelow (r + 1) :=
  have := H.metrizableSpace_level
  fun _ hl _ hx => exists_totalD_augmentedCochains_eq H.openAugmentation.face_face
    H.isProperMap_face (fun p => (H.nonempty_smallCones_level p).some)
    H.exists_face_openAugmentation_eq hl hx

end FurtherNotions.CompactifiedHypercovering
