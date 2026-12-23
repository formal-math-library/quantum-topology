/-
Maps from a simplex that send its boundary to the base point.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.PointedTower
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Maps from a simplex that send its boundary to the base point

For a based space `Z` the maps `Δᵐ → Z` that send the boundary to the base point form a based space
`S(m)`. A map `I × Δᵐ → Δᵐ⁺¹` that is bijective inside and sends the boundary to the boundary makes
`S(m + 1)` the loop space of `S(m)`.

## Main definitions

* `ComplementaryLemmas.simplexLoops`: the space `S(m)`.
* `ComplementaryLemmas.IsPrism`: the maps `I × Δᵐ → Δᵐ⁺¹`.
* `ComplementaryLemmas.IsPrism.toLoops`, `ComplementaryLemmas.IsPrism.ofLoops`: the two maps between `S(m + 1)`
  and the loops of `S(m)`.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- Composing with a surjective map from a compact space to a Hausdorff space embeds one space of
maps in another. -/
theorem isInducing_precomp {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] [CompactSpace A] [T2Space B] (q : C(A, B)) (hq : Function.Surjective q) :
    Topology.IsInducing fun g : C(B, Z) => g.comp q := by
  refine ⟨le_antisymm (ContinuousMap.continuous_precomp q).le_induced ?_⟩
  rw [ContinuousMap.compactOpen_eq]
  refine le_generateFrom ?_
  rintro _ ⟨K, hK, U, hU, rfl⟩
  refine ⟨{h | Set.MapsTo h (q ⁻¹' K) U}, ContinuousMap.isOpen_setOfPred_mapsTo
    (hK.isClosed.preimage q.continuous).isCompact hU,
    Set.ext fun g => ⟨fun h x hx => ?_, fun h x hx => h hx⟩⟩
  obtain ⟨a, rfl⟩ := hq x
  exact h hx

/-- A continuous family of maps on `A` that factor through a surjection `q` from `A` to `B` as a
continuous family of maps on `B`, for a compact space `A` and a Hausdorff space `B`. -/
def descend {P A B Z : Type*} [TopologicalSpace P] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] [CompactSpace A] [T2Space B] (q : C(A, B)) (hq : Function.Surjective q)
    (u : C(P, C(A, Z))) (hu : ∀ p, Function.FactorsThrough (u p) q) : C(P, C(B, Z)) :=
  ⟨fun p => (Topology.IsQuotientMap.of_surjective_continuous hq q.continuous).lift (u p) (hu p),
    (isInducing_precomp q hq).continuous_iff.2 (u.continuous.congr fun _ =>
      (Topology.IsQuotientMap.lift_comp _ _ _).symm)⟩

/-- The value of the family of maps on `B`. -/
theorem descend_apply {P A B Z : Type*} [TopologicalSpace P] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Z] [CompactSpace A] [T2Space B] (q : C(A, B))
    (hq : Function.Surjective q) (u : C(P, C(A, Z))) (hu : ∀ p, Function.FactorsThrough (u p) q)
    (p : P) (a : A) : descend q hq u hu p (q a) = u p a :=
  DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp
    (.of_surjective_continuous hq q.continuous) (u p) (hu p)) a

/-- A point of the based space of loops as a path. -/
abbrev loopPath {X : PointedTop.{u}} (p : pointedLoops X) : Path X.base X.base := p

/-- The based space of maps `Δᵐ → Z` that send the boundary to the base point. -/
def simplexLoops (m : ℕ) (Z : PointedTop.{u}) : PointedTop.{u} :=
  ⟨{g : C(stdSimplex ℝ (Fin (m + 1)), Z) // ∀ w, (∃ i, w i = 0) → g w = Z.base},
    ⟨.const _ Z.base, fun _ _ => rfl⟩⟩

/-- The map of spaces `S(m)` that a based map induces. -/
def simplexLoopsMap (m : ℕ) {Z Z' : PointedTop.{u}} (f : Z ⟶ Z') :
    simplexLoops m Z ⟶ simplexLoops m Z' :=
  ⟨⟨fun g => ⟨f.1.comp g.1, fun w hw => (congrArg f.1 (g.2 w hw)).trans f.2⟩,
    ((ContinuousMap.continuous_postcomp f.1).comp continuous_subtype_val).subtype_mk _⟩,
    Subtype.ext (ContinuousMap.ext fun _ => f.2)⟩

/-- A map `q` from the prism `I × Δᵐ` to the simplex `Δᵐ⁺¹` that is surjective, sends the boundary
and only the boundary to the boundary, and is injective elsewhere. -/
structure IsPrism {m : ℕ} (q : C(I × stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (m + 2)))) :
    Prop where
  /-- The map is surjective. -/
  surjective : Function.Surjective q
  /-- The boundary, and only the boundary, is sent to the boundary. -/
  boundary_iff (p) : (∃ i, q p i = 0) ↔ p.1 = 0 ∨ p.1 = 1 ∨ ∃ i, p.2 i = 0
  /-- The map is injective outside the boundary. -/
  eq_or (p p') : q p = q p' → p = p' ∨ ∃ i, q p i = 0

namespace IsPrism

variable {m : ℕ} {q : C(I × stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (m + 2)))} (h : IsPrism q)
  {Z : PointedTop.{u}}

/-- A map `Δᵐ⁺¹ → Z` as a loop of maps `Δᵐ → Z`. -/
def toLoops : simplexLoops (m + 1) Z ⟶ pointedLoops (simplexLoops m Z) :=
  ⟨⟨fun g =>
    { toFun := fun t => ⟨(g.1.comp q).curry t,
        fun z hz => g.2 _ ((h.boundary_iff (t, z)).2 (Or.inr (Or.inr hz)))⟩
      continuous_toFun := (ContinuousMap.continuous _).subtype_mk _
      source' := Subtype.ext (ContinuousMap.ext fun z =>
        g.2 _ ((h.boundary_iff (0, z)).2 (Or.inl rfl)))
      target' := Subtype.ext (ContinuousMap.ext fun z =>
        g.2 _ ((h.boundary_iff (1, z)).2 (Or.inr (Or.inl rfl)))) }, by
    refine Path.continuous_uncurry_iff.1 (Continuous.subtype_mk
      (ContinuousMap.continuous_of_continuous_uncurry
        (fun p : simplexLoops (m + 1) Z × I => (p.1.1.comp q).curry p.2) ?_) _)
    exact continuous_eval.comp ((continuous_subtype_val.comp (continuous_fst.comp
      continuous_fst)).prodMk (q.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd)))⟩, rfl⟩

/-- A loop of maps `Δᵐ → Z` as a map on the prism. -/
def uncurryLoop : C(pointedLoops (simplexLoops m Z), C(I × stdSimplex ℝ (Fin (m + 1)), Z)) :=
  ContinuousMap.curry ⟨fun p => (loopPath p.1 p.2.1).1 p.2.2, by
    have h₁ : Continuous fun p : Path (simplexLoops m Z).base (simplexLoops m Z).base ×
        I × stdSimplex ℝ (Fin (m + 1)) => p.1 p.2.1 :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact continuous_eval.comp ((continuous_subtype_val.comp h₁).prodMk
      (continuous_snd.comp continuous_snd))⟩

/-- On the boundary of the prism a loop of maps is at the base point. -/
theorem uncurryLoop_of_boundary (p : pointedLoops (simplexLoops m Z))
    (x : I × stdSimplex ℝ (Fin (m + 1))) (hx : x.1 = 0 ∨ x.1 = 1 ∨ ∃ i, x.2 i = 0) :
    uncurryLoop p x = Z.base := by
  rcases hx with hx | hx | hx
  · refine (congrArg (fun t => (loopPath p t).1 x.2) hx).trans ?_
    rw [Path.source]
    rfl
  · refine (congrArg (fun t => (loopPath p t).1 x.2) hx).trans ?_
    rw [Path.target]
    rfl
  · exact (loopPath p x.1).2 _ hx

include h in
/-- A loop of maps `Δᵐ → Z`, as a map on the prism, factors through the simplex `Δᵐ⁺¹`. -/
theorem factorsThrough (p : pointedLoops (simplexLoops m Z)) :
    Function.FactorsThrough (uncurryLoop p) q := by
  intro x x' hx
  obtain rfl | hb := h.eq_or x x' hx
  · rfl
  · rw [uncurryLoop_of_boundary p x ((h.boundary_iff x).1 hb),
      uncurryLoop_of_boundary p x' ((h.boundary_iff x').1 (by rwa [← hx]))]

/-- A loop of maps `Δᵐ → Z` as a map `Δᵐ⁺¹ → Z`. -/
def ofLoops : pointedLoops (simplexLoops m Z) ⟶ simplexLoops (m + 1) Z :=
  ⟨⟨fun p => ⟨descend q h.surjective uncurryLoop h.factorsThrough p, fun w hw => by
      obtain ⟨x, rfl⟩ := h.surjective w
      exact (descend_apply ..).trans
        (uncurryLoop_of_boundary p x ((h.boundary_iff x).1 hw))⟩,
    (ContinuousMap.continuous _).subtype_mk _⟩, by
    refine Subtype.ext (ContinuousMap.ext fun w => ?_)
    obtain ⟨x, rfl⟩ := h.surjective w
    exact descend_apply q h.surjective uncurryLoop h.factorsThrough
      (pointedLoops (simplexLoops m Z)).base x⟩

/-- The value of the map that a loop of maps defines. -/
theorem ofLoops_apply (p : pointedLoops (simplexLoops m Z)) (t : I)
    (z : stdSimplex ℝ (Fin (m + 1))) : (h.ofLoops.1 p).1 (q (t, z)) = (loopPath p t).1 z :=
  descend_apply q h.surjective uncurryLoop h.factorsThrough p (t, z)

/-- Turning a map into a loop of maps and back gives the map. -/
theorem toLoops_ofLoops : h.toLoops ≫ h.ofLoops = 𝟙 (simplexLoops (m + 1) Z) := by
  refine Subtype.ext (ContinuousMap.ext fun g => Subtype.ext (ContinuousMap.ext fun w => ?_))
  obtain ⟨x, rfl⟩ := h.surjective w
  exact h.ofLoops_apply (h.toLoops.1 g) x.1 x.2

/-- Turning a loop of maps into a map and back gives the loop. -/
theorem ofLoops_toLoops : h.ofLoops ≫ h.toLoops = 𝟙 (pointedLoops (simplexLoops m Z)) :=
  Subtype.ext (ContinuousMap.ext fun p => Path.ext (funext fun t => Subtype.ext
    (ContinuousMap.ext fun z => h.ofLoops_apply p t z)))

end IsPrism

end ComplementaryLemmas
