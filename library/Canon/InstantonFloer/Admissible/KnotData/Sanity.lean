/-
Tests for instanton knot homology.
-/
import Canon.InstantonFloer.Admissible.KnotData
import Canon.InstantonFloer.Admissible.KnotData.Models.BookData
import Canon.InstantonFloer.Admissible.KnotData.Models.EveryKnot
import Canon.InstantonFloer.Admissible.KnotData.Models.NoSurface
import Canon.Lemmas.GaugeAnalysis.KnotSummands
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.Exists
import Canon.Lemmas.FurtherNotions.ClosureFrame.KnotData
import Canon.Lemmas.FurtherNotions.ClosureFrame.KnotDataChoices
import Canon.Lemmas.FurtherNotions.InstantonFloer.Admissible.Models.SuturedTorus
import Canon.Lemmas.FurtherNotions.InstantonFloer.Invariance

/-!
# Tests for instanton knot homology

The exterior of the great circle closes up to the three-torus, where the homology is known.  There
`KHI` of the unknot is a line in degree zero, half of the homology of the three-torus, with the
Euler characteristic `-1`.  Every knot of the 3-sphere has data on the closure of the source, and
there the metric, the perturbation and the orientations do not matter.

The binding of an open book whose page is a torus with a hole has a closure that is the product of a
surface of genus two and the circle.  There `KHI` has dimension four and lies in the degrees `-1`,
`0` and `1`, and the Euler characteristics of the summands have both signs.

Every knot of a closed connected oriented 3-manifold has data, whether it bounds a surface or not.
For a knot that bounds no surface all of `KHI` has the degree zero.
-/

noncomputable section

namespace InstantonFloer.Admissible.KnotDataSanity

open scoped Manifold ContDiff
open Module Set FurtherNotions.KnotTorus
open GaugeAnalysis.TwistedTorus (dualCircle)
open Knot.SphereTube (greatCircle)

/-! ### The unknot -/

/-- Example. The great circle with the closure of its exterior on the flat three-torus, a coordinate
circle as curve, the flat metric and no perturbation. -/
def unknot (d : OrientationData (TorusModel.data TorusModel.isGood)) : KnotData greatCircle where
  geometry := flatClosure
  curve := dualCircle
  isOddCurve := isStandardCurve_dualCircle.isOddCurve
  disjoint_inclM := isStandardCurve_dualCircle.disjoint_inclM
  floerData := TorusModel.data TorusModel.isGood
  orientations := d
  knotHomology := _
  knotHomology_eq := rfl

/-- Example. Such data exist.  They are those of the source: the closure is the preferred one, by an
annulus and with a torus as surface, and the curve is the circle through the base point. -/
theorem exists_unknot :
    ∃ d, GaugeAnalysis.IsPreferredClosure (unknot d).geometry ∧ (unknot d).geometry.closure.genus = 1 ∧
      IsStandardCurve (unknot d).geometry.closure (unknot d).curve := by
  obtain ⟨d⟩ := nonempty_orientationData (TorusModel.data TorusModel.isGood)
  exact ⟨d, GaugeAnalysis.PreferredClosure.isPreferredClosure_of_edges _ rfl fun i z =>
    (flatClosure.closure.glue i z ⟨1, by norm_num⟩).symm.trans ((inclT_top _).trans
      (flatClosure.closure.glue i z ⟨-1, by norm_num⟩)), genus_flatClosure,
    isStandardCurve_dualCircle⟩

/-- Computed value. **The instanton knot homology of the unknot** on this closure is one line, in
degree zero, for every curve, metric, perturbation and orientations.  It is half of the homology of
the closed manifold. -/
theorem khi_unknot {D : KnotData greatCircle} (hD : D.geometry = flatClosure) :
    finrank ℂ D.orientations.homology = 2 ∧ finrank ℂ D.knotHomology = 1 ∧
      D.khi 0 = D.knotHomology ∧ ∀ i ≠ 0, D.khi i = ⊥ := by
  obtain ⟨G, w, hw, _, a, d, S, hS⟩ := D
  obtain rfl : G = flatClosure := hD
  obtain ⟨h2, h0, -⟩ := values_of_meetsOddly hw.meetsOddly d
  exact ⟨h2, hS ▸ finrank_suturedHomology hw.meetsOddly d, doubledEigenPart_zero (h0 _),
    fun i hi => doubledEigenPart_of_ne (h0 _) hi⟩

/-- Computed value. The Euler characteristic of the unknot is `-1`, with the sign of the source:
minus the Alexander polynomial. -/
theorem khiEuler_unknot (d : OrientationData (TorusModel.data TorusModel.isGood)) (i : ℤ) :
    d.euler ((unknot d).khi i) = if i = 0 then -1 else 0 := by
  obtain ⟨-, h1, h0, h⟩ := khi_unknot (D := unknot d) rfl
  have e : d.euler ((unknot d).khi i) = -finrank ℂ ↥((unknot d).khi i) :=
    gradedDifference_eq_neg (parityPart_zero d) (parityPart_one d)
  rw [e]
  split_ifs with hi
  · rw [hi, h0, h1, Nat.cast_one]
  · rw [h i hi, finrank_bot, Nat.cast_zero, neg_zero]

/-- Computed value. Some data of the unknot have all these values: the homology of the closed
manifold has dimension two and is odd, the operator of the capped disc vanishes on it, and `KHI` is
a line in degree zero.  The curve does not cross the capped disc oddly. -/
theorem exists_values_unknot :
    ∃ D : KnotData greatCircle, finrank ℂ D.orientations.homology = 2 ∧
      D.orientations.mu D.cappedSurface = 0 ∧ ¬ MeetsOddly D.cappedSurface D.curve ∧
      D.orientations.parityPart 0 = ⊥ ∧ D.orientations.parityPart 1 = ⊤ ∧
      finrank ℂ D.knotHomology = 1 ∧ D.khi 0 = D.knotHomology ∧ (∀ i ≠ 0, D.khi i = ⊥) ∧
      ∀ i, D.orientations.euler (D.khi i) = if i = 0 then -1 else 0 :=
  (nonempty_orientationData (TorusModel.data TorusModel.isGood)).elim fun d =>
    have h := khi_unknot (D := unknot d) rfl
    ⟨unknot d, h.1, (values_of_meetsOddly (unknot d).meetsOddly d).2.1 (unknot d).cappedSurface,
      fun hw => not_odd_ncard (fun _ hq => cappedDual_eq_one hq) hw.2, parityPart_zero d,
      parityPart_one d, h.2.1, h.2.2.1, h.2.2.2, khiEuler_unknot d⟩

/-- Computed value. On one closure of the unknot each instanton knot homology group is a line: for
no curve, metric, perturbation and orientations it is zero, or the whole homology of the closed
manifold. -/
theorem exists_line_unknot :
    ∃ D : KnotData greatCircle, ∀ D' : KnotData greatCircle, D'.geometry = D.geometry →
      finrank ℂ D'.knotHomology = 1 :=
  exists_unknot.elim fun d _ => ⟨unknot d, fun _ h => (khi_unknot h).2.1⟩

/-! ### Every knot -/

/-- Agreement with the source. **Every knot of the 3-sphere has its instanton knot homology** on the
closure `Y₁` of the source and with its curve.  There all metrics, perturbations and orientations of
the generators give the same homology, summand by summand, and the same Euler characteristics. -/
theorem exists_knotHomology
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ D : KnotData K, GaugeAnalysis.IsPreferredClosure D.geometry ∧
      IsStandardCurve D.geometry.closure D.curve ∧
      ∀ (D' : KnotData K) (h : D'.geometry = D.geometry), h ▸ D'.curve = D.curve →
        Nonempty (D.knotHomology ≃ₗ[ℂ] D'.knotHomology) ∧
          ∀ i, Nonempty (D.khi i ≃ₗ[ℂ] D'.khi i) ∧
            D.orientations.euler (D.khi i) = D'.orientations.euler (D'.khi i) := by
  have hK : ∃ D : KnotData K, GaugeAnalysis.IsPreferredClosure D.geometry ∧
      IsStandardCurve D.geometry.closure D.curve ∧
      Nonempty (InstantonFloer.Closed.OrientedFrame D.geometry.orientation) := by
    obtain ⟨G, w, hG, hw, he⟩ := FurtherNotions.ClosureFrame.exists_closure_orientedFrame K
    obtain ⟨D, rfl, rfl⟩ := FurtherNotions.ClosureFrame.exists_knotData_of_isOddCurve G he
      hw.isOddCurve hw.disjoint_inclM
    exact ⟨D, hG, hw, he⟩
  exact hK.imp fun D ⟨hG, hw, he⟩ => ⟨hG, hw, fun _ h h' =>
    have := FurtherProofs.InstantonKnot.connectedSpace_knotClosure D.geometry
    FurtherNotions.ClosureFrame.nonempty_knotHomology_equiv h h' he⟩

/-- Property. For all data the homology is finite dimensional, and its summands are independent
subspaces of it. -/
theorem summands {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (D : KnotData K) :
    FiniteDimensional ℂ D.knotHomology ∧ iSupIndep D.khi ∧ (⨆ i, D.khi i) ≤ D.knotHomology :=
  ⟨GaugeAnalysis.finiteDimensional_khi D, GaugeAnalysis.iSupIndep_khi D, GaugeAnalysis.iSup_khi_le D⟩

/-! ### Curves -/

/-- Non-example. A circle on the surface of a closure can miss the exterior and have data and
orientations for its instanton homology, but it is the curve of no knot data. -/
theorem exists_not_curve :
    ∃ (G : Sutured.KnotClosure greatCircle) (w : Set G.Y) (a : FloerData G.orientation w),
      Disjoint w (range G.closure.inclM) ∧ Nonempty (OrientationData a) ∧
        ∀ D : KnotData greatCircle, D.geometry = G → ¬ HEq D.curve w := by
  refine ⟨turnedClosure, dualCircle, TorusModel.data TorusModel.isGood,
    disjoint_dualCircle_turnedClosure, nonempty_orientationData _, fun D hD hc => ?_⟩
  obtain ⟨G, w, hw, _, a, d⟩ := D
  obtain rfl : G = turnedClosure := hD
  obtain rfl := eq_of_heq hc
  exact not_isOddCurve_dualCircle hw

/-- Non-example. A circle that crosses the surface of a closure once but runs through the exterior
can have data and orientations for its instanton homology, but it is the curve of no knot data. -/
theorem exists_not_curve_exterior :
    ∃ (G : Sutured.KnotClosure greatCircle) (w : Set G.Y) (a : FloerData G.orientation w),
      IsOddCurve G.closure w ∧ Nonempty (OrientationData a) ∧
        ∀ D : KnotData greatCircle, D.geometry = G → ¬ HEq D.curve w := by
  refine ⟨shearedClosure, dualCircle, TorusModel.data TorusModel.isGood,
    isOddCurve_shearedClosure, nonempty_orientationData _, fun D hD hc => ?_⟩
  obtain ⟨G, w, _, hM, a, d⟩ := D
  obtain rfl : G = shearedClosure := hD
  obtain rfl := eq_of_heq hc
  exact not_disjoint_dualCircle_shearedClosure hM

end InstantonFloer.Admissible.KnotDataSanity

namespace Supplements.KnotDataSanity

open scoped Manifold ContDiff
open Module Set InstantonFloer.Admissible

/-! ### A knot of genus one -/

/-- Computed value. **The summands of a knot of genus one.**  Some knot with a torus with a hole as
Seifert surface has summands of dimensions one, two and one in the degrees `-1`, `0` and `1`.  In
degree one the operator of the capped surface has the eigenvalue `2`.  That of the surface of the
closure vanishes. -/
theorem exists_genus_one :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z)
      (_ : IsManifold (𝓡 3) ∞ Z) (oZ : Manifold.Orientation (𝓡 3) Z) (K : Knot.Link (𝓡 3) Z 1)
      (D : KnotData K oZ), Surface.IsOfType D.geometry.seifertSurface 1 1 0 ∧
      (∀ i, finrank ℂ (D.khi i) = if i = 0 then 2 else if |i| = 1 then 1 else 0) ∧
      (∃ x ∈ D.khi 1, x ≠ 0 ∧ D.orientations.mu D.cappedSurface x = (2 : ℂ) • x) ∧
      D.orientations.mu D.geometry.closure.fibreSurface = 0 :=
  have ⟨_, ⟨d⟩⟩ := TorusBook.exists_orientationData
  ⟨_, _, _, _, _, _, TorusBook.bookData d, TorusBook.isOfType_page, TorusBook.finrank_khi d,
    TorusBook.exists_eigenvector d, TorusBook.mu_fibreSurface d⟩

/-- Computed value. **Euler characteristics of both signs.**  For some knot of genus one they are,
up to one common sign, those of the polynomial `t - 2 + t⁻¹`. -/
theorem exists_euler :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z)
      (_ : IsManifold (𝓡 3) ∞ Z) (oZ : Manifold.Orientation (𝓡 3) Z) (K : Knot.Link (𝓡 3) Z 1)
      (D : KnotData K oZ) (s : ℤ), |s| = 1 ∧
      ∀ i, D.orientations.euler (D.khi i) = if i = 0 then -2 * s else if |i| = 1 then s else 0 :=
  have ⟨_, ⟨d⟩⟩ := TorusBook.exists_orientationData
  ⟨_, _, _, _, _, _, TorusBook.bookData d, TorusBook.exists_euler d⟩

/-- Agreement with the source. **Every knot of a closed oriented 3-manifold has its instanton knot
homology**, whether it bounds a surface or not.  Every surface that it bounds may grade the group.
The manifold is connected and comes with a frame; by Stiefel's theorem there is one. -/
theorem nonempty_knotData {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]
    [ConnectedSpace Z] {oZ : Manifold.Orientation (𝓡 3) Z}
    (e : Nonempty (InstantonFloer.Closed.OrientedFrame oZ)) (K : Knot.Link (𝓡 3) Z 1) :
    Nonempty (KnotData K oZ) ∧ ∀ F, Knot.IsSeifertSurface K F →
      ∃ D : KnotData K oZ, D.geometry.seifertSurface = F := by
  have h (F : Set Z) (hF : Knot.IsSeifertSurface K F) :
      ∃ D : KnotData K oZ, D.geometry.seifertSurface = F :=
    (exists_knotData e (.inl hF)).imp fun _ hD => hD.1
  refine ⟨?_, h⟩
  by_cases hK : ∃ F, Knot.IsSeifertSurface K F
  · exact hK.elim fun F hF => (h F hF).nonempty
  · exact (exists_knotData e (.inr ⟨rfl, not_exists.1 hK⟩)).nonempty

/-- Example. **A knot that bounds no surface has an instanton knot homology, too**, such as a circle
factor of the three-torus. -/
theorem exists_forall_not_isSeifertSurface : ∃ (Z : Type) (_ : TopologicalSpace Z)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z)
    (oZ : Manifold.Orientation (𝓡 3) Z) (K : Knot.Link (𝓡 3) Z 1),
    (∀ F, ¬ Knot.IsSeifertSurface K F) ∧ Nonempty (KnotData K oZ) :=
  ⟨_, _, _, _, _, _, not_isSeifertSurface_torusCircle, (nonempty_knotData
    FurtherProofs.InstantonKnot.isProductOf_threeTorus.nonempty_orientedFrame _).1⟩

/-- Property. **The homology of a knot that bounds no surface is not split**: all of it has the
degree zero. -/
theorem khi_of_forall_not_isSeifertSurface {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1}
    {oZ : Manifold.Orientation (𝓡 3) Z} (D : KnotData K oZ)
    (e : Nonempty (InstantonFloer.Closed.OrientedFrame D.geometry.orientation))
    (h : ∀ F, ¬ Knot.IsSeifertSurface K F) :
    D.khi 0 = D.knotHomology ∧ ∀ i ≠ 0, D.khi i = ⊥ :=
  (Supplements.khi_of_forall_not_isSeifertSurface D e h).2

/-! ### Euler characteristics -/

section Euler

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}
  (d : OrientationData a)

/-- Property. **The Euler characteristic of the whole homology counts the generators**: the even
ones positively and the odd ones negatively. -/
theorem exists_euler_top (e : InstantonFloer.Closed.OrientedFrame o) :
    ∃ ε, GaugeAnalysis.IsCanonicalParity d ε ∧
      d.euler ⊤ = Nat.card {x // ε x = 0} - Nat.card {x // ε x = 1} := by
  have := a.t2Space
  have := a.compactSpace
  have hw := a.isAdmissible.choose_spec.1
  have := GaugeAnalysis.finite_criticalClass_of_isTransverseCurve a hw
  obtain ⟨ε, hε⟩ := FurtherProofs.InstantonKnot.exists_isCanonicalParity d
  have h := OrientationData.finrank_parityPart_add hw
    (FurtherProofs.InstantonKnot.isParity_of_isCanonicalParity hε)
    (LinearMap.congr_fun (d.differential_comp_differential e))
  refine ⟨ε, hε, ?_⟩
  rw [OrientationData.euler, gradedDifference, top_inf_eq, top_inf_eq,
    FurtherProofs.InstantonKnot.parityPart_eq_degreePart hε]
  omega

/-- Property. **The Euler characteristic is additive** on independent subspaces that are the sums of
their even and odd parts. -/
theorem euler_sup [FiniteDimensional ℂ d.homology] {S T : Submodule ℂ d.homology}
    (hS : S ≤ S ⊓ d.parityPart 0 ⊔ S ⊓ d.parityPart 1)
    (hT : T ≤ T ⊓ d.parityPart 0 ⊔ T ⊓ d.parityPart 1) (h : Disjoint S T) :
    d.euler (S ⊔ T) = d.euler S + d.euler T := by
  have key (p q : ZMod 2) (hpq : Disjoint (d.parityPart p) (d.parityPart q))
      (hS : S ≤ S ⊓ d.parityPart p ⊔ S ⊓ d.parityPart q)
      (hT : T ≤ T ⊓ d.parityPart p ⊔ T ⊓ d.parityPart q) :
      finrank ℂ ↥((S ⊔ T) ⊓ d.parityPart p) =
        finrank ℂ ↥(S ⊓ d.parityPart p) + finrank ℂ ↥(T ⊓ d.parityPart p) := by
    have h1 : (S ⊔ T) ⊓ d.parityPart p = S ⊓ d.parityPart p ⊔ T ⊓ d.parityPart p := by
      refine le_antisymm ?_ (sup_le (inf_le_inf_right _ le_sup_left)
        (inf_le_inf_right _ le_sup_right))
      rintro x ⟨hx, hxp⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨s0, hs0, s1, hs1, rfl⟩ := Submodule.mem_sup.1 (hS hs)
      obtain ⟨t0, ht0, t1, ht1, rfl⟩ := Submodule.mem_sup.1 (hT ht)
      have h2 : s1 + t1 = 0 := by
        refine Submodule.disjoint_def.1 hpq _ ?_ (add_mem hs1.2 ht1.2)
        have h3 := sub_mem hxp (add_mem hs0.2 ht0.2)
        rwa [show s0 + s1 + (t0 + t1) - (s0 + t0) = s1 + t1 by abel] at h3
      rw [show s0 + s1 + (t0 + t1) = s0 + t0 + (s1 + t1) by abel, h2, add_zero]
      exact add_mem (Submodule.mem_sup_left hs0) (Submodule.mem_sup_right ht0)
    rw [h1, ← Submodule.finrank_sup_add_finrank_inf_eq, (h.mono inf_le_left inf_le_left).eq_bot,
      finrank_bot, add_zero]
  have hd := d.isCompl_even_odd.disjoint
  simp only [OrientationData.euler, gradedDifference, key 0 1 hd hS hT,
    key 1 0 hd.symm (hS.trans_eq (sup_comm _ _)) (hT.trans_eq (sup_comm _ _))]
  push_cast
  ring

end Euler

end Supplements.KnotDataSanity

end
