/-
Labels of rims in the fundamental groups of the translates of the boundary.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.DiscClass
import Canon.Other.Proofs.Lemmas.Manifold.PL.RimWalk
import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Place
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscBicollar
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.RootCocycle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Labels of rims in the translates

For a map of the boundary to itself the segments get as labels their classes in the fundamental
groups at all base points after every number of steps. Shifting the number of steps carries the
labels of an image segment to those of the segment, so classes of patterns cut out by them are
invariant. A rim that is null-homotopic in the boundary has labels.

## Main definitions

* `SmithConjecture.translateLabel`: the labels.
* `SmithConjecture.shiftLabels`: the shift of the number of steps.

## Main results

* `SmithConjecture.exists_potential_of_nullhomotopic`: labels along a null-homotopic set.
* `SmithConjecture.shiftLabels_translateLabel`: labels of images.
-/

open Set Function Topology

noncomputable section

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E} {Y : Type*}
  [TopologicalSpace Y]

/-- Along a subset on which a map is null-homotopic the labels have a potential. -/
theorem exists_potential_of_nullhomotopic (ρ : C(R, Y)) {S : Set E} (hS : S ⊆ R)
    (hnull : (ρ.comp ⟨Set.inclusion hS, continuous_inclusion hS⟩).Nullhomotopic) (y₀ : Y) :
    ∃ H : E → FundamentalGroup Y y₀, ∀ u v, segment ℝ u v ⊆ S →
      H v = H u * rimLabel y₀ ρ u v := by
  classical
  obtain ⟨c, ⟨F⟩⟩ := hnull
  set ι : C(S, Y) := ρ.comp ⟨Set.inclusion hS, continuous_inclusion hS⟩
  let τ : ∀ z : S, Path (ι z) c := fun z ↦ F.evalAt z
  have hτ : ∀ {v u : S} (q : Path v u),
      (Path.Homotopic.Quotient.mk (q.map ι.continuous)).trans (Path.Homotopic.Quotient.mk (τ u)) =
        Path.Homotopic.Quotient.mk (τ v) := fun {v u} q ↦ by
    have h : ((q.map ι.continuous).trans (τ u)).Homotopic ((τ v).trans (Path.refl c)) := by
      have h := Path.Homotopic.map_trans_evalAt F q
      have e : q.map (map_continuous (ContinuousMap.const S c)) = Path.refl c := Path.ext rfl
      exact e ▸ h
    rw [← Path.Homotopic.Quotient.eq] at h
    simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl] using h
  by_cases hc : Joined y₀ c
  · let A : E → FundamentalGroup Y y₀ := fun z ↦
      if hz : z ∈ S then loopAt (hc.trans (Joined.symm ⟨τ ⟨z, hz⟩⟩)) hc
        (Path.Homotopic.Quotient.mk (τ ⟨z, hz⟩))
      else 1
    refine ⟨A, fun u v huv ↦ ?_⟩
    have huS := huv (left_mem_segment ℝ u v)
    have hvS := huv (right_mem_segment ℝ u v)
    have hvuS : segment ℝ v u ⊆ S := segment_symm ℝ v u ▸ huv
    rw [rimLabel_of_subset ρ (hvuS.trans hS) (hc.trans (Joined.symm ⟨τ ⟨v, hvS⟩⟩))
      (hc.trans (Joined.symm ⟨τ ⟨u, huS⟩⟩))]
    simp only [A, dif_pos huS, dif_pos hvS]
    rw [← hτ (segPath hvuS)]
    exact loopAt_trans _ _ hc _ _
  · refine ⟨fun _ ↦ 1, fun u v huv ↦ ?_⟩
    rw [rimLabel, dif_neg, mul_one]
    rintro ⟨hvu, hj⟩
    exact hc (hj.trans ⟨τ ⟨v, huv (right_mem_segment ℝ u v)⟩⟩)

/-- The iterates of a map of a space to itself. -/
def iterateMap (φ : C(R, R)) (i : ℕ) : C(R, R) := ⟨φ^[i], φ.continuous.iterate i⟩

/-- The labels of a segment in all translates of `R`. -/
def translateLabel (φ : C(R, R)) (a b : E) : ℕ → ∀ y : R, FundamentalGroup R y :=
  fun i y ↦ rimLabel y (iterateMap φ i) a b

/-- The labels multiply inside a convex part of `R`. -/
theorem translateLabel_mul (φ : C(R, R)) {C : Set E} (hC : Convex ℝ C) (hCR : C ⊆ R) {a b c : E}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) :
    translateLabel φ a b * translateLabel φ b c = translateLabel φ a c :=
  funext fun i ↦ funext fun _ ↦ rimLabel_mul (iterateMap φ i) hC hCR ha hb hc

variable (R) in
/-- The shift of the number of steps by `k`. -/
def shiftLabels (k : ℕ) :
    (ℕ → ∀ y : R, FundamentalGroup R y) →* (ℕ → ∀ y : R, FundamentalGroup R y) where
  toFun h i := h (i + k)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **Labels of images**: when the map is linear and of period `k + 1`, the shift by `k` takes
the labels of the image of a segment to those of the segment. -/
theorem shiftLabels_translateLabel (φ : C(R, R)) (A : E →L[ℝ] E) (hφ : ∀ z : R, (φ z : E) = A z)
    {k : ℕ} (hper : ∀ z, φ^[k + 1] z = z) {a b : E} (hab : segment ℝ b a ⊆ R) :
    shiftLabels R k (translateLabel φ (A a) (A b)) = translateLabel φ a b := by
  funext i y
  show rimLabel y (iterateMap φ (i + k)) (A a) (A b) = rimLabel y (iterateMap φ i) a b
  have h := rimLabel_comp (y₀ := y) (iterateMap φ (i + k)) φ (fun z ↦ hφ z) hab
    (g := A.toContinuousAffineMap) fun z _ ↦ rfl
  have hcomp : (iterateMap φ (i + k)).comp φ = iterateMap φ i :=
    ContinuousMap.ext fun z ↦ by
      show φ^[i + k] (φ z) = φ^[i] z
      rw [← iterate_succ_apply, Nat.succ_eq_add_one, add_assoc, iterate_add_apply, hper]
  rw [hcomp] at h
  exact h.symm

open TetraComplex Exchange in
/-- A null-homotopic rim of placed arcs has labels. -/
theorem exists_isRimLabel_of_nullhomotopic {M : Type*} [TopologicalSpace M] {T : Triangulation M}
    (hX : IsPLManifoldSet 3 T.geometricComplex.space)
    (φ : C(plBoundary 3 T.geometricComplex.space, plBoundary 3 T.geometricComplex.space))
    (P : T.tetraComplex.Pattern) {S : Set (Fin T.numVertices → ℝ)}
    (hS : S ⊆ plBoundary 3 T.geometricComplex.space)
    (hnull : (⟨Set.inclusion hS, continuous_inclusion hS⟩ :
      C(S, plBoundary 3 T.geometricComplex.space)).Nullhomotopic)
    (hseg : ∀ F x, P.IsIncidence F x → T.tetraComplex.IsBoundaryTriangle F →
      segment ℝ (place x) (place (P.partner F x)) ⊆ S) :
    ∃ f, IsRimLabel P (fun a b ↦ translateLabel φ (unitVertex a) (unitVertex b)) f := by
  classical
  choose H hH using fun i y ↦ exists_potential_of_nullhomotopic
    (iterateMap φ i) hS (hnull.comp_right (iterateMap φ i)) y
  let f : Finset (Fin T.numVertices) × ℤ → ℕ →
      ∀ y : plBoundary 3 T.geometricComplex.space, FundamentalGroup _ y := fun x ↦
    if hx : x.1.Nonempty then
      (fun i y ↦ H i y (place x)) * translateLabel φ (place x) (unitVertex (x.1.min' hx))
    else 1
  refine ⟨f, fun F x hi hb a b ha hb' ↦ ?_⟩
  have hxn : x.1.Nonempty := ⟨a, ha.1⟩
  have hyn : (P.partner F x).1.Nonempty := ⟨b, hb'.1⟩
  simp only [f, dif_pos hxn, dif_pos hyn, (x.1.isLeast_min' hxn).unique ha,
    ((P.partner F x).1.isLeast_min' hyn).unique hb']
  have hpl : ∀ {z}, P.IsIncidence F z → place z ∈ closedSimplex F := fun hz ↦
    closedSimplex_mono hz.2.2 (Triangulation.mem_closedSimplex_iff_isWeight.2
      (isWeight_place (P.card_fst hz.2.1)))
  have hv : ∀ {c}, c ∈ F → unitVertex c ∈ closedSimplex F := Triangulation.unitVertex_mem
  have hC := Triangulation.convex_closedSimplex F
  have hCR := Triangulation.closedSimplex_subset_plBoundary hX hb
  have hH' : (fun i y ↦ H i y (place (P.partner F x))) =
      (fun i y ↦ H i y (place x)) * translateLabel φ (place x) (place (P.partner F x)) :=
    funext fun i ↦ funext fun y ↦ hH i y _ _ (hseg F x hi hb)
  have haF := hv (hi.2.2 ha.1)
  have hbF := hv (hi.partner.2.2 hb'.1)
  rw [hH', mul_assoc, translateLabel_mul φ hC hCR (hpl hi) (hpl hi.partner) hbF, mul_assoc,
    translateLabel_mul φ hC hCR (hpl hi) haF hbF]

end SmithConjecture
