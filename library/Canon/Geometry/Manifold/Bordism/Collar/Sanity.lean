import Canon.Geometry.Manifold.Bordism.Collar
import Canon.Geometry.Manifold.Bordism.Collar.Widening.FurtherChecks2
import Canon.Lemmas.Manifold.ConnectedSum.Arc
import Canon.Lemmas.Manifold.ConnectedSum.Opposite
import Canon.Lemmas.Manifold.ConnectedSum.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for collared manifolds

The product collar `(−ε, ε) × Y` on a closed manifold `Y`, with the circle as the example; the
embedding of `Y`, the two sides of `Y` in the collar, and the opposite collared manifold.
Non-examples: a line (not compact) and a closed interval (it has a boundary).

## Connected sums

The connected sum of two cobordisms `M : ∅ → Y₁` and `N : Y₀ → ∅`.  Example: the sphere is the
connected sum of two spheres, `Sⁿ⁺¹ # Sⁿ⁺¹ = Sⁿ⁺¹`, in every dimension.  Example with ends that
are not empty: in dimension one the connected sum of two arcs, `B¹ # B¹ : S⁰ → S⁰`, is the
cylinder over the two points; it is not connected, so the bound on the dimension in the first
property is needed.  Properties: a connected sum of connected manifolds of dimension at least
two is connected; a connected sum is not empty; the dual of a connected sum is the connected sum
of the duals in the other order; the connected sum of manifolds without boundary is commutative;
a cobordism diffeomorphic to a connected sum is one.  Non-examples: the disjoint union of two
spheres is not a connected sum of two spheres; nor is any cobordism that is not connected, for
connected summands of dimension at least two; nor are there summands with a boundary on the
wrong side; nor are the two arcs side by side the connected sum of the two arcs, although they
have the manifold and the orientation of the cylinder: the ends of a connected sum are those of
the summands.  Orientations: the two balls of a
connected sum carry opposite orientations, that is, the two ball charts have opposite orientation
characters at the points that the inversion matches.  The definition reads its orientation
clauses also at the centres of the two balls, where the two maps into the sum are unconstrained;
this is harmless: asking them off the centres gives the same notion.
-/

noncomputable section

namespace CollaredManifold

open Set Topology Manifold TopologicalSpace
open scoped ContDiff

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The product collar of a closed manifold `Y`: `Ŷ = (−ε, ε) × Y`, with the identity as collar
and a prescribed arrow of time. -/
def product (I : ModelWithCorners ℝ E H) (Y : Type u) [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] [CompactSpace Y] [T2Space Y] (hY : I.boundary Y = ∅) (ε : ℝ) (hε : 0 < ε)
    (arrow : Y → ℤˣ) (harrow : IsLocallyConstant arrow) : CollaredManifold.{u} I where
  Y := Y
  boundary_eq_empty := hY
  thickening := (⟨Ioo (-ε) ε, isOpen_Ioo⟩ : Opens ℝ) × Y
  ε := ε
  ε_pos := hε
  embedding y := (⟨0, ⟨neg_lt_zero.2 hε, hε⟩⟩, y)
  collar := Diffeomorph.refl _ _ _
  collar_zero _ := rfl
  arrow := arrow
  isLocallyConstant_arrow := harrow

section General

variable (C : CollaredManifold.{u} I)

/-- The sign of a unit of `ℤ`, read in `ℝ`, is `1` or `-1`. -/
theorem arrow_cast_eq (s : ℤˣ) : ((s : ℤ) : ℝ) = 1 ∨ ((s : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- The zero of the interval `(−ε, ε)`. -/
def zero : (⟨Ioo (-C.ε) C.ε, isOpen_Ioo⟩ : Opens ℝ) :=
  ⟨0, show (0 : ℝ) ∈ Ioo (-C.ε) C.ε from ⟨by linarith [C.ε_pos], C.ε_pos⟩⟩

/-- The embedding of `Y` is the zero slice of the collar. -/
theorem incl_eq (y : C.Y) : C.incl y = C.collar (C.zero, y) := (C.collar_zero y).symm

/-- The range of the embedding is the image of `{0} × Y`. -/
theorem range_incl : range C.incl = C.collar '' {p | (p.1 : ℝ) = 0} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(C.zero, y), rfl, (C.incl_eq y).symm⟩
  · rintro ⟨⟨t, y⟩, ht, rfl⟩
    exact ⟨y, (C.incl_eq y).trans (congrArg C.collar (Prod.ext (Subtype.ext ht.symm) rfl))⟩

/-- The embedding `Y → Ŷ` is injective. -/
theorem injective_incl : Function.Injective C.incl := fun _ _ h =>
  (Prod.ext_iff.1
    (C.collar.injective (((C.incl_eq _).symm.trans h).trans (C.incl_eq _)))).2

/-- The embedding `Y → Ŷ` is a smooth embedding. -/
theorem incl_isSmoothEmbedding : IsSmoothEmbedding I (𝓘(ℝ).prod I) ∞ C.incl :=
  isSmoothEmbedding_incl C

/-- `Y` itself is not in the future. -/
theorem incl_notMem_future (y : C.Y) : C.incl y ∉ C.future := by
  rintro ⟨p, hp, h⟩
  have h1 : p = (C.zero, y) := C.collar.injective (h.trans (C.incl_eq y))
  subst h1
  simp [zero] at hp

/-- The future side of `Y` is open in `Ŷ`. -/
theorem isOpen_future : IsOpen C.future := by
  refine C.collar.toHomeomorph.isOpenMap _ ?_
  have hc : Continuous fun p : (⟨Ioo (-C.ε) C.ε, isOpen_Ioo⟩ : Opens ℝ) × C.Y =>
      (p.1 : ℝ) * ((C.arrow p.2 : ℤ) : ℝ) :=
    (continuous_subtype_val.comp continuous_fst).mul
      ((C.isLocallyConstant_arrow.comp fun s : ℤˣ => ((s : ℤ) : ℝ)).continuous.comp
        continuous_snd)
  exact isOpen_lt continuous_const hc

/-- The opposite collared manifold has the same `Y`, the same `Ŷ`, the same width and the same
collar. -/
theorem reverse_fields : C.reverse.Y = C.Y ∧ C.reverse.thickening = C.thickening ∧
    C.reverse.ε = C.ε ∧ C.reverse.incl = C.incl :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The arrow of time of the opposite collared manifold is the opposite one. -/
theorem reverse_arrow (y : C.Y) : C.reverse.arrow y = -C.arrow y := rfl

/-- Taking the opposite twice gives the collared manifold back. -/
theorem reverse_reverse : C.reverse.reverse = C := by
  cases C
  simp [reverse]

/-- The future of the opposite collared manifold is the past: the points `collar (t, y)` with
`t` against the arrow. -/
theorem reverse_future :
    C.reverse.future = C.collar '' {p | (p.1 : ℝ) * ((C.arrow p.2 : ℤ) : ℝ) < 0} := by
  have hneg : ∀ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) = -((s : ℤ) : ℝ) := fun s => by
    push_cast [Units.val_neg]; rfl
  change C.collar '' {p | 0 < (p.1 : ℝ) * (((-C.arrow p.2 : ℤˣ) : ℤ) : ℝ)} = _
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, hneg]
  constructor <;> intro h <;> linarith

/-- No point of `Ŷ` is both in the future and in the past. -/
theorem disjoint_future_reverse_future : Disjoint C.future C.reverse.future := by
  rw [reverse_future, Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  have h1 : q = p := C.collar.injective h
  subst h1
  exact lt_asymm (a := (0 : ℝ)) hp hq

/-- `Ŷ` is the union of the future, the past and `Y`: off `Y`, every point lies on one side. -/
theorem future_union_reverse_future : C.future ∪ C.reverse.future = (range C.incl)ᶜ := by
  rw [reverse_future, range_incl]
  change C.collar '' _ ∪ C.collar '' _ = (C.collar '' _)ᶜ
  rw [← image_union, ← image_compl_eq (f := C.collar) C.collar.bijective]
  congr 1
  ext p
  simp only [mem_union, mem_compl_iff, Set.mem_ofPred_eq]
  rcases arrow_cast_eq (C.arrow p.2) with h | h <;> rw [h] <;>
    rcases lt_trichotomy (p.1 : ℝ) 0 with h0 | h0 | h0
  · simp [h0, h0.ne]
  · simp [h0]
  · simp [h0, h0.ne']
  · simp [h0, h0.ne]
  · simp [h0]
  · simp [h0, h0.ne']

/-- A collared manifold with `Y` not empty differs from its opposite. -/
theorem reverse_ne_self [Nonempty C.Y] : C.reverse ≠ C := fun h => by
  obtain ⟨y⟩ := ‹Nonempty C.Y›
  have key : ∀ D : CollaredManifold.{u} I, D = C → HEq D.arrow C.arrow := by
    rintro D rfl; rfl
  have h1 : C.reverse.arrow y = C.arrow y := congrFun (eq_of_heq (key C.reverse h)) y
  rw [reverse_arrow] at h1
  rcases Int.units_eq_one_or (C.arrow y) with h2 | h2 <;> rw [h2] at h1 <;>
    exact absurd h1 (by decide)

/-- The collar read backwards, with the arrow of time reversed as well, has the same embedding
and the same future: the future is a side of `Y` in `Ŷ`, not a feature of the parametrisation. -/
theorem flip_incl_future : C.flip.incl = C.incl ∧ C.flip.future = C.future :=
  flip_incl_and_future C

/-- Both sides of a non-empty `Y` are inhabited. -/
theorem future_nonempty [Nonempty C.Y] : C.future.Nonempty ∧ C.reverse.future.Nonempty := by
  obtain ⟨y⟩ := ‹Nonempty C.Y›
  have hε := C.ε_pos
  have hp : (C.ε / 2) ∈ Ioo (-C.ε) C.ε := ⟨by linarith, by linarith⟩
  have hn : -(C.ε / 2) ∈ Ioo (-C.ε) C.ε := ⟨by linarith, by linarith⟩
  rw [reverse_future]
  rcases arrow_cast_eq (C.arrow y) with h | h
  · exact ⟨⟨_, (⟨C.ε / 2, hp⟩, y), by simp [h, hε], rfl⟩,
      ⟨_, (⟨-(C.ε / 2), hn⟩, y), by simp [h, hε], rfl⟩⟩
  · exact ⟨⟨_, (⟨-(C.ε / 2), hn⟩, y), by simp [h, hε], rfl⟩,
      ⟨_, (⟨C.ε / 2, hp⟩, y), by simp [h, hε], rfl⟩⟩

/-- On a connected `Y` the arrow of time is constant. -/
theorem arrow_eq_of_preconnectedSpace [PreconnectedSpace C.Y] (y y' : C.Y) :
    C.arrow y = C.arrow y' :=
  C.isLocallyConstant_arrow.apply_eq_of_preconnectedSpace y y'

end General

section Product

variable (Y : Type u) [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [CompactSpace Y]
  [T2Space Y] (hY : I.boundary Y = ∅) (ε : ℝ) (hε : 0 < ε) (arrow : Y → ℤˣ)
  (harrow : IsLocallyConstant arrow)

/-- In the product collar, `Y` sits in `(−ε, ε) × Y` as the slice `{0} × Y`. -/
theorem product_incl (y : Y) :
    (product I Y hY ε hε arrow harrow).incl y =
      ((⟨0, ⟨by linarith, hε⟩⟩ : (⟨Ioo (-ε) ε, isOpen_Ioo⟩ : Opens ℝ)), y) :=
  rfl

/-- In the product collar, the future is the set of `(t, y)` with `t` on the side of the arrow
at `y`. -/
theorem product_future :
    (product I Y hY ε hε arrow harrow).future =
      {p : (⟨Ioo (-ε) ε, isOpen_Ioo⟩ : Opens ℝ) × Y | 0 < (p.1 : ℝ) * ((arrow p.2 : ℤ) : ℝ)} :=
  image_id _

/-- The opposite of a product collar is the product collar with the opposite arrow. -/
theorem product_reverse :
    (product I Y hY ε hε arrow harrow).reverse =
      product I Y hY ε hε (fun y => -arrow y) (harrow.comp fun s => -s) :=
  rfl

end Product

section Examples

/-- The circle is a smooth manifold of class `C^∞`. -/
instance instIsManifoldCircle : IsManifold (𝓡 1) ∞ Circle :=
  IsManifold.of_le (m := ∞) (n := ω) le_top

/-- The circle with its product collar `(−1, 1) × S¹` and the arrow of time towards `t > 0`. -/
def circle : CollaredManifold.{0} (𝓡 1) :=
  product (𝓡 1) Circle ModelWithCorners.Boundaryless.boundary_eq_empty 1 one_pos (fun _ => 1)
    (IsLocallyConstant.const 1)

/-- The future of the circle in `(−1, 1) × S¹` is `(0, 1) × S¹`. -/
theorem circle_future :
    circle.future = {p : (⟨Ioo (-1) 1, isOpen_Ioo⟩ : Opens ℝ) × Circle | 0 < (p.1 : ℝ)} := by
  refine (product_future ..).trans ?_
  ext p
  simp

/-- The future of the opposite circle is `(−1, 0) × S¹`. -/
theorem circle_reverse_future :
    circle.reverse.future =
      {p : (⟨Ioo (-1) 1, isOpen_Ioo⟩ : Opens ℝ) × Circle | (p.1 : ℝ) < 0} := by
  rw [reverse_future]
  refine (image_id _).trans ?_
  ext p
  change (p.1 : ℝ) * (((1 : ℤˣ) : ℤ) : ℝ) < 0 ↔ (p.1 : ℝ) < 0
  simp

/-- The circle and its opposite are different collared manifolds. -/
theorem circle_reverse_ne : circle.reverse ≠ circle := by
  have : Nonempty circle.Y := ⟨(1 : Circle)⟩
  exact reverse_ne_self circle

/-- The future of the circle reversed twice is again `(0, 1) × S¹`. -/
theorem circle_reverse_reverse_future :
    circle.reverse.reverse.future =
      {p : (⟨Ioo (-1) 1, isOpen_Ioo⟩ : Opens ℝ) × Circle | 0 < (p.1 : ℝ)} := by
  rw [reverse_future]
  refine (image_id _).trans ?_
  ext p
  change (p.1 : ℝ) * (((-1 : ℤˣ) : ℤ) : ℝ) < 0 ↔ 0 < (p.1 : ℝ)
  simp

/-- The circle at time `0` is not in its own future. -/
theorem circle_incl_notMem_future : circle.incl (1 : Circle) ∉ circle.future :=
  incl_notMem_future circle _

/-- On every collared circle the arrow of time is constant. -/
theorem circle_arrow_const (C : CollaredManifold.{0} (𝓡 1)) (e : C.Y ≃ₜ Circle) (y y' : C.Y) :
    C.arrow y = C.arrow y' := by
  have : PreconnectedSpace C.Y :=
    (e.symm.surjective.connectedSpace e.symm.continuous).toPreconnectedSpace
  exact arrow_eq_of_preconnectedSpace C y y'

/-- The opposite of a collared circle again has one arrow of time along the whole circle. -/
theorem circle_reverse_arrow_const (C : CollaredManifold.{0} (𝓡 1)) (e : C.Y ≃ₜ Circle)
    (y y' : C.Y) : C.reverse.arrow y = C.reverse.arrow y' := by
  rw [reverse_arrow, reverse_arrow, circle_arrow_const C e y y']

/-- A line is not the manifold of a collared manifold: it is not compact. -/
theorem not_nonempty_homeomorph_line (C : CollaredManifold.{0} (𝓡 1)) :
    ¬ Nonempty (C.Y ≃ₜ EuclideanSpace ℝ (Fin 1)) := by
  rintro ⟨e⟩
  have : CompactSpace (EuclideanSpace ℝ (Fin 1)) := e.compactSpace
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin 1))).noncompact_univ
    isCompact_univ

/-- A closed interval is not the manifold of a collared manifold: it has a boundary. -/
theorem not_nonempty_diffeomorph_Icc (C : CollaredManifold.{0} (𝓡∂ 1)) :
    ¬ Nonempty (Diffeomorph (𝓡∂ 1) (𝓡∂ 1) C.Y (Icc (0 : ℝ) 1) ∞) := by
  rintro ⟨Φ⟩
  have h := Φ.preimage_boundary (by simp)
  rw [C.boundary_eq_empty, boundary_Icc] at h
  have h1 : Φ.symm ⊥ ∈ Φ ⁻¹' ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) := by simp
  rw [h] at h1
  exact h1

end Examples

end CollaredManifold

namespace ClosedOrientedManifold

open Set Topology Manifold
open scoped ContDiff

universe u

variable {n : ℕ}

/-- The identity preserves the orientation of a cobordism. -/
theorem Cobordism.isPreservedBy_id {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W : Cobordism Y₀ Y₁) :
    W.orientation.IsPreservedBy W.orientation id := by
  intro x b b' hb
  obtain rfl : b' = b := Module.Basis.eq_of_apply_eq fun i => by
    rw [hb i, mfderiv_id]
    rfl
  rfl

/-- Example: the sphere is the connected sum of two spheres, `Sⁿ⁺¹ # Sⁿ⁺¹ = Sⁿ⁺¹`, in every
dimension.  The two summands are glued along the two stereographic ball charts of the sphere,
which the inversion in the unit sphere matches on the punctured balls; both maps into the sum
are the identity. -/
theorem isConnectedSum_sphere (n : ℕ) :
    IsConnectedSum (Cobordism.sphere n) (Cobordism.sphere n) (Cobordism.sphere n) := by
  refine ⟨inferInstance, inferInstance, Cobordism.sphereChart n, Cobordism.sphereChart' n, id, id,
    Cobordism.isSmoothEmbedding_sphereChart n, ?_, Cobordism.isSmoothEmbedding_sphereChart' n, ?_,
    IsSmoothEmbedding.of_opens _, IsSmoothEmbedding.of_opens _, ?_, ?_,
    fun x hx => Cobordism.sphereChart_eq_sphereChart'_inversion n hx,
    Cobordism.isPreservedBy_id _, Cobordism.isPreservedBy_id _, rfl, rfl⟩
  · rw [Cobordism.range_sphereChart]
    exact isOpen_compl_singleton
  · rw [Cobordism.range_sphereChart']
    exact isOpen_compl_singleton
  · rw [image_id, image_id]
    refine eq_univ_of_forall fun y => ?_
    by_contra h
    rw [mem_union, not_or, notMem_compl_iff, notMem_compl_iff] at h
    exact Cobordism.sphereChart_zero_ne n (h.1.symm.trans h.2)
  · rw [image_id, image_id, image_id, ← Cobordism.range_sphereChart]
    ext y
    constructor
    · rintro ⟨hy, x, rfl⟩
      exact ⟨x, fun hx => hy (by rw [hx]; rfl), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun h => hx ((Cobordism.isSmoothEmbedding_sphereChart n).isEmbedding.injective h),
        x, rfl⟩

/-- The example is of the source's kind: the sphere is connected, and it is a cobordism from the
empty manifold to the empty manifold. -/
theorem connectedSpace_sphere (n : ℕ) :
    ConnectedSpace (Cobordism.sphere n).W ∧ IsEmpty (ClosedOrientedManifold.empty n) :=
  ⟨inferInstance, inferInstance⟩

/-- In a connected space, the complement of the centre of a ball chart of dimension at
least two is connected. -/
theorem isConnected_compl_chart_center {X : Type*} [TopologicalSpace X] [T1Space X]
    [ConnectedSpace X] {m : ℕ} (hm : 1 < m) {β : EuclideanSpace ℝ (Fin m) → X}
    (hβ : Continuous β) (hinj : Function.Injective β) (ho : IsOpen (range β)) :
    IsConnected ({β 0}ᶜ : Set X) := by
  have hP : IsConnected (β '' {0}ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Module.lt_rank_of_lt_finrank (by rw [finrank_euclideanSpace_fin]; exact hm)) 0).image β
      hβ.continuousOn
  have hPS : β '' {0}ᶜ ⊆ {β 0}ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact hx (hinj h)
  -- if the punctured ball misses `v`, the ball may be added to `u`
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → {β 0}ᶜ ⊆ u ∪ v → ({β 0}ᶜ ∩ u).Nonempty →
      ({β 0}ᶜ ∩ v).Nonempty → β '' {0}ᶜ ∩ v = ∅ → ({β 0}ᶜ ∩ (u ∩ v)).Nonempty := by
    intro u v hu hv huv hu' hv' hPv
    obtain ⟨y, -, hy1, hy2, hy3⟩ := isPreconnected_univ (α := X) (u ∪ range β) (v ∩ {β 0}ᶜ)
      (hu.union ho) (hv.inter isOpen_compl_singleton)
      (fun y _ => by
        by_cases hy : y = β 0
        · exact Or.inl (Or.inr ⟨0, hy.symm⟩)
        · rcases huv hy with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨h, hy⟩)
      ⟨β 0, mem_univ _, Or.inr ⟨0, rfl⟩⟩
      (by
        obtain ⟨y, hy, hyv⟩ := hv'
        exact ⟨y, mem_univ _, hyv, hy⟩)
    rcases hy1 with hyu | ⟨x, rfl⟩
    · exact ⟨y, hy3, hyu, hy2⟩
    · have hx : β x ∈ β '' {0}ᶜ ∩ v := ⟨⟨x, fun hx => hy3 (by rw [hx]; rfl), rfl⟩, hy2⟩
      rw [hPv] at hx
      exact hx.elim
  refine ⟨hP.nonempty.mono hPS, fun u v hu hv huv hu' hv' => ?_⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  by_cases h1 : (β '' {0}ᶜ ∩ u).Nonempty
  · by_cases h2 : (β '' {0}ᶜ ∩ v).Nonempty
    · obtain ⟨y, hy, hyuv⟩ := hP.isPreconnected u v hu hv (hPS.trans huv) h1 h2
      have hy' : y ∈ {β 0}ᶜ ∩ (u ∩ v) := ⟨hPS hy, hyuv⟩
      rw [hne] at hy'
      exact hy'
    · obtain ⟨y, hy⟩ := key u v hu hv huv hu' hv' (not_nonempty_iff_eq_empty.1 h2)
      rw [hne] at hy
      exact hy
  · obtain ⟨y, hy⟩ := key v u hv hu (by rwa [union_comm]) hv' hu'
      (not_nonempty_iff_eq_empty.1 h1)
    rw [inter_comm v u, hne] at hy
    exact hy

variable {Z Z' Y₀ Y₁ : ClosedOrientedManifold.{u} n} {M : Cobordism Z Y₁} {N : Cobordism Y₀ Z'}
  {K : Cobordism Y₀ Y₁}

/-- The two punctured summands of a connected sum meet in it. -/
theorem nonempty_inter_of_eq_image {β : EuclideanSpace ℝ (Fin (n + 1)) → M.W}
    {β' : EuclideanSpace ℝ (Fin (n + 1)) → N.W} {e : M.W → K.W} {e' : N.W → K.W}
    (hint : e '' {β 0}ᶜ ∩ e' '' {β' 0}ᶜ = e '' (β '' {0}ᶜ)) :
    (e '' {β 0}ᶜ ∩ e' '' {β' 0}ᶜ).Nonempty := by
  rw [hint]
  obtain ⟨x, hx⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (n + 1)))
  exact ⟨e (β x), β x, ⟨x, hx, rfl⟩, rfl⟩

/-- Property: a connected sum is connected as soon as each summand stays connected when a point
is removed. -/
theorem IsConnectedSum.connectedSpace_of_isConnected_compl (h : IsConnectedSum M N K)
    (hM : ∀ p : M.W, IsConnected ({p}ᶜ : Set M.W))
    (hN : ∀ p : N.W, IsConnected ({p}ᶜ : Set N.W)) : ConnectedSpace K.W := by
  obtain ⟨-, -, β, β', e, e', -, -, -, -, he, he', hcov, hint, -⟩ := h
  exact connectedSpace_iff_univ.2 (hcov ▸ IsConnected.union (nonempty_inter_of_eq_image hint)
    ((hM (β 0)).image e (continuousOn_iff_continuous_domRestrict.2 he.isEmbedding.continuous))
    ((hN (β' 0)).image e' (continuousOn_iff_continuous_domRestrict.2 he'.isEmbedding.continuous)))

/-- Property (the connectedness asserted with the definition): a connected sum of connected
manifolds of dimension at least two is connected.  Here the manifolds have dimension `n + 1`,
so the condition is `1 ≤ n`. -/
theorem IsConnectedSum.connectedSpace (h : IsConnectedSum M N K) (hn : 1 ≤ n)
    [ConnectedSpace M.W] [ConnectedSpace N.W] : ConnectedSpace K.W := by
  obtain ⟨-, -, β, β', e, e', hβ, hβo, hβ', hβo', he, he', hcov, hint, -⟩ := h
  exact connectedSpace_iff_univ.2 (hcov ▸ IsConnected.union (nonempty_inter_of_eq_image hint)
    ((isConnected_compl_chart_center (by omega) hβ.isEmbedding.continuous
      hβ.isEmbedding.injective hβo).image e
      (continuousOn_iff_continuous_domRestrict.2 he.isEmbedding.continuous))
    ((isConnected_compl_chart_center (by omega) hβ'.isEmbedding.continuous
      hβ'.isEmbedding.injective hβo').image e'
      (continuousOn_iff_continuous_domRestrict.2 he'.isEmbedding.continuous)))

/-- Non-example: a cobordism whose manifold is not connected is not a connected sum of connected
manifolds of dimension at least two. -/
theorem not_isConnectedSum_of_not_connectedSpace (hn : 1 ≤ n) [ConnectedSpace M.W]
    [ConnectedSpace N.W] (hK : ¬ ConnectedSpace K.W) : ¬ IsConnectedSum M N K :=
  fun h => hK (h.connectedSpace hn)

/-- Non-example: the disjoint union of two spheres is not a connected sum of two spheres, in any
dimension: the connected sum differs from the disjoint union. -/
theorem not_isConnectedSum_sphere_twoSpheres (n : ℕ) :
    ¬ IsConnectedSum (Cobordism.sphere n) (Cobordism.sphere n) (Cobordism.twoSpheres n) :=
  fun h => Cobordism.twoSpheres.not_connectedSpace n
    (h.connectedSpace_of_isConnected_compl (Cobordism.sphere.isConnected_compl_singleton n)
      (Cobordism.sphere.isConnected_compl_singleton n))

open IntervalsOverPoints in
/-- Example with ends that are not empty, in dimension one: the connected sum of two arcs,
`B¹ # B¹ : S⁰ → S⁰`, is the cylinder over the two points.  The arcs are glued along the two
parametrisations `1/2 ± arctan x / π` of their open parts by the line, which the inversion
matches on the punctured line; each arc is cut at its midpoint, and its two halves go to the two
arcs of the cylinder, the ends to the ends. -/
theorem isConnectedSum_arc :
    IsConnectedSum Cobordism.arcOut Cobordism.arcIn Cobordism.zeroSphereCylinder := by
  have hab : (Sum.inl 0 : zeroSphere) ≠ Sum.inr 0 := Sum.inl_ne_inr
  refine ⟨inferInstance, inferInstance, arcChart 1, arcChart (-1),
    arcSplit (Sum.inl 0) (Sum.inr 0), arcSplit (Sum.inr 0) (Sum.inl 0),
    isSmoothEmbedding_arcChart (Or.inl rfl), isOpen_range_arcChart (Or.inl rfl),
    isSmoothEmbedding_arcChart (Or.inr rfl), isOpen_range_arcChart (Or.inr rfl),
    isSmoothEmbedding_arcSplit hab (arcChart_zero (Or.inl rfl)),
    isSmoothEmbedding_arcSplit hab.symm (arcChart_zero (Or.inr rfl)), ?_, ?_,
    fun x hx => arcSplit_arcChart_inversion _ _ hx,
    fun p c c' hc => orientation_arcSplit_iff hab p c c' hc,
    fun p c c' hc => orientation_arcSplit_iff hab.symm p c c' hc,
    Cobordism.arcSplit_comp_arcOut_inclOut, Cobordism.arcSplit_comp_arcIn_inclIn⟩
  · rw [arcChart_zero (Or.inl rfl), arcChart_zero (Or.inr rfl)]
    exact arcSplit_image_union hab Cobordism.zeroSphere_eq_or_eq
  · rw [arcChart_zero (Or.inl rfl), arcChart_zero (Or.inr rfl)]
    exact arcSplit_image_inter hab (Or.inl rfl)

/-- The bound on the dimension is needed for connectedness: in dimension one the two arcs are
connected and their ends are not empty, and their connected sum, the cylinder over the two
points, is not connected. -/
theorem exists_isConnectedSum_not_connectedSpace :
    ∃ (Y : ClosedOrientedManifold.{0} 0) (M : Cobordism (empty 0) Y) (N : Cobordism Y (empty 0))
      (K : Cobordism Y Y), Nonempty Y ∧ ConnectedSpace M.W ∧ ConnectedSpace N.W ∧
        IsConnectedSum M N K ∧ ¬ ConnectedSpace K.W :=
  ⟨zeroSphere, Cobordism.arcOut, Cobordism.arcIn, Cobordism.zeroSphereCylinder, ⟨Sum.inl 0⟩,
    Cobordism.arcOut.connectedSpace, Cobordism.arcIn.connectedSpace, isConnectedSum_arc,
    Cobordism.zeroSphereCylinder.not_connectedSpace⟩

/-- Non-example: the two arcs side by side are not the connected sum of the two arcs, although
their manifold and their orientation are those of the cylinder over the two points, which is:
the ends of a connected sum are the ends of the summands.  Here the ends of the first arc lie
on one arc and those of the second on the other, so the two would not meet. -/
theorem not_isConnectedSum_arc_disjointArcs :
    ¬ IsConnectedSum Cobordism.arcOut Cobordism.arcIn Cobordism.disjointArcs := by
  rintro ⟨-, -, β, β', e, e', hβ, -, hβ', -, he, he', -, -, hglue, -, -, hout, hin⟩
  exact Cobordism.disjointArcs.not_glue hβ.isEmbedding.injective hβ'.isEmbedding.injective
    (continuousOn_iff_continuous_domRestrict.2 he.isEmbedding.continuous)
    (continuousOn_iff_continuous_domRestrict.2 he'.isEmbedding.continuous) hglue hout hin

/-- Property: a connected sum is not empty. -/
theorem IsConnectedSum.nonempty (h : IsConnectedSum M N K) : Nonempty K.W := by
  obtain ⟨-, -, β, -, e, -, -⟩ := h
  exact ⟨e (β 0)⟩

/-- Non-example: a cobordism with an incoming boundary is not the first summand of a connected
sum, and one with an outgoing boundary is not the second: the summands are read as `∅ → Y₁` and
`Y₀ → ∅`. -/
theorem not_isConnectedSum_of_nonempty (hZ : Nonempty Z ∨ Nonempty Z') :
    ¬ IsConnectedSum M N K := by
  rintro ⟨h, h', -⟩
  rcases hZ with ⟨⟨z⟩⟩ | ⟨⟨z⟩⟩
  · exact h.elim z
  · exact h'.elim z

/-- A map that preserves two orientations preserves the reversed ones. -/
theorem isPreservedBy_neg {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] [TopologicalSpace X'] [ChartedSpace H X']
    [IsManifold I 1 X'] {m : ℕ} {o : TangentOrientation I X m} {o' : TangentOrientation I X' m}
    {f : X → X'} (h : o.IsPreservedBy o' f) : o.neg.IsPreservedBy o'.neg f := fun x b b' hb =>
  (IntervalOverPoint.orientation_eq_neg_iff b _).trans
    ((not_congr (h x b b' hb)).trans (IntervalOverPoint.orientation_eq_neg_iff b' _).symm)

/-- The inversion `x ↦ x / ‖x‖²` in the unit sphere keeps the punctured space and is its
own inverse there. -/
theorem inversion_inversion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}
    (hx : x ≠ 0) :
    (‖x‖ ^ 2)⁻¹ • x ≠ 0 ∧ (‖(‖x‖ ^ 2)⁻¹ • x‖ ^ 2)⁻¹ • (‖x‖ ^ 2)⁻¹ • x = x := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  refine ⟨smul_ne_zero (inv_ne_zero (pow_ne_zero 2 hr)) hx, ?_⟩
  rw [smul_smul, norm_smul, norm_inv, norm_pow, norm_norm]
  have h1 : (((‖x‖ ^ 2)⁻¹ * ‖x‖) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ = 1 := by
    field_simp
  rw [h1, one_smul]

/-- A gluing by the inversion, read from the second ball: the two maps also agree
through the inversion in the other direction, and the two punctured balls have the same image. -/
theorem inversion_glue_symm {X X' Y : Type*} {m : ℕ} {β : EuclideanSpace ℝ (Fin m) → X}
    {β' : EuclideanSpace ℝ (Fin m) → X'} {e : X → Y} {e' : X' → Y}
    (hglue : ∀ x ≠ 0, e (β x) = e' (β' ((‖x‖ ^ 2)⁻¹ • x))) :
    (∀ x ≠ 0, e' (β' x) = e (β ((‖x‖ ^ 2)⁻¹ • x))) ∧ e '' (β '' {0}ᶜ) = e' '' (β' '' {0}ᶜ) := by
  have hglue' : ∀ x ≠ 0, e' (β' x) = e (β ((‖x‖ ^ 2)⁻¹ • x)) := fun x hx => by
    rw [hglue _ (inversion_inversion hx).1, (inversion_inversion hx).2]
  refine ⟨hglue', Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, (inversion_inversion hx).1, rfl⟩, (hglue x hx).symm⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, (inversion_inversion hx).1, rfl⟩, (hglue' x hx).symm⟩

/-- Property: the connected sum is symmetric under duality.  Reversing the orientations and
reading the three cobordisms backwards exchanges the two summands, `(M # N)* = N* # M*`: the
same ball charts and maps serve, because the inversion is its own inverse. -/
theorem IsConnectedSum.dual (h : IsConnectedSum M N K) : IsConnectedSum N.dual M.dual K.dual := by
  obtain ⟨hZ, hZ', β, β', e, e', hβ, hβo, hβ', hβo', he, he', hcov, hint, hglue, ho, ho', hout,
    hin⟩ := h
  obtain ⟨hglue', himg⟩ := inversion_glue_symm hglue
  exact ⟨hZ', hZ, β', β, e', e, hβ', hβo', hβ, hβo, he', he, (union_comm _ _).trans hcov,
    (inter_comm _ _).trans (hint.trans himg), hglue', isPreservedBy_neg ho', isPreservedBy_neg ho,
    hin, hout⟩

/-- Property: the connected sum of manifolds without boundary is commutative, `M # N = N # M`:
for cobordisms from an empty manifold to itself the two summands may be exchanged. -/
theorem IsConnectedSum.symm {Y : ClosedOrientedManifold.{u} n} {M N K : Cobordism Y Y}
    (h : IsConnectedSum M N K) : IsConnectedSum N M K := by
  obtain ⟨hY, -, β, β', e, e', hβ, hβo, hβ', hβo', he, he', hcov, hint, hglue, ho, ho', -, -⟩ := h
  obtain ⟨hglue', himg⟩ := inversion_glue_symm hglue
  exact ⟨hY, hY, β', β, e', e, hβ', hβo', hβ, hβo, he', he, (union_comm _ _).trans hcov,
    (inter_comm _ _).trans (hint.trans himg), hglue', ho', ho, funext fun y => hY.elim y,
    funext fun y => hY.elim y⟩

/-- A map that preserves orientations, followed by an orientation-preserving
diffeomorphism, preserves orientations.  Where the map is not differentiable nothing is asked,
because its derivative, which is then zero, carries no basis to a basis. -/
theorem isPreservedBy_diffeomorph_comp {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X X' X'' : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] [TopologicalSpace X'] [ChartedSpace H X']
    [IsManifold I 1 X'] [TopologicalSpace X''] [ChartedSpace H X''] [IsManifold I 1 X''] {m : ℕ}
    {o : TangentOrientation I X (m + 1)} {o' : TangentOrientation I X' (m + 1)}
    {o'' : TangentOrientation I X'' (m + 1)} {f : X → X'} (φ : Diffeomorph I I X' X'' ∞)
    (hf : o.IsPreservedBy o' f) (hφ : o'.IsPreservedBy o'' φ) : o.IsPreservedBy o'' (φ ∘ f) := by
  intro x b b'' hb
  by_cases hd : MDifferentiableAt I I f x
  · have hc : mfderiv I I (φ ∘ f) x = (mfderiv I I φ (f x)).comp (mfderiv I I f x) :=
      mfderiv_comp x ((φ.mdifferentiable (by simp)) (f x)) hd
    let D := φ.mfderivToContinuousLinearEquiv (by simp) (f x)
    let b' : Module.Basis (Fin (m + 1)) ℝ (TangentSpace I (f x)) := b''.map D.symm.toLinearEquiv
    have hb' : ∀ i, b' i = mfderiv I I f x (b i) := fun i => by
      change D.symm (b'' i) = _
      rw [hb i, hc]
      exact D.symm_apply_apply _
    have hb'' : ∀ i, b'' i = mfderiv I I φ (f x) (b' i) := fun i =>
      (D.apply_symm_apply (b'' i)).symm
    exact (hf x b b' hb').trans (hφ (f x) b' b'' hb'')
  · have hd' : ¬ MDifferentiableAt I I (φ ∘ f) x := fun h => hd <| by
      have h2 := ((φ.symm.mdifferentiable (by simp)) (φ (f x))).comp x h
      have h3 : (φ.symm ∘ φ ∘ f) = f := funext fun y => φ.symm_apply_apply (f y)
      rwa [h3] at h2
    have h0 := hb 0
    rw [mfderiv_zero_of_not_mdifferentiableAt hd'] at h0
    exact (b''.ne_zero 0 h0).elim

/-- Property: the connected sum is a notion of cobordisms up to diffeomorphism.  A cobordism
that is diffeomorphic to a connected sum of `M` and `N`, by an orientation-preserving
diffeomorphism that respects the two ends, is itself a connected sum of `M` and `N`. -/
theorem IsConnectedSum.of_diffeomorphic {K' : Cobordism Y₀ Y₁} (h : IsConnectedSum M N K)
    (hK : K.Diffeomorphic K') : IsConnectedSum M N K' := by
  obtain ⟨hZ, hZ', β, β', e, e', hβ, hβo, hβ', hβo', he, he', hcov, hint, hglue, ho, ho', hout,
    hin⟩ := h
  obtain ⟨φ, hφ, hφin, hφout⟩ := hK
  have hinj : Function.Injective φ := φ.injective
  have hsurj : Function.Surjective φ := φ.surjective
  refine ⟨hZ, hZ', β, β', φ ∘ e, φ ∘ e', hβ, hβo, hβ', hβo', he.diffeomorph_comp φ,
    he'.diffeomorph_comp φ, ?_, ?_, fun x hx => congrArg φ (hglue x hx),
    isPreservedBy_diffeomorph_comp φ ho hφ, isPreservedBy_diffeomorph_comp φ ho' hφ, ?_, ?_⟩
  · rw [image_comp, image_comp, ← image_union, hcov, image_univ, hsurj.range_eq]
  · rw [image_comp, image_comp, image_comp, ← image_inter hinj, hint]
  · rw [Function.comp_assoc, hout, hφout]
  · rw [Function.comp_assoc, hin, hφin]

/-- The value of a map at a point that is not isolated may be changed so that the map
preserves orientations there, if it preserves them at all other points.  With a value at which
the map is not continuous its derivative at the point is zero and carries no basis to a basis,
so that nothing is asked at the point. -/
theorem exists_eq_off_isPreservedBy {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] [T1Space X] [TopologicalSpace X'] [ChartedSpace H X']
    [IsManifold I 1 X'] [T2Space X'] [Nontrivial X'] {m : ℕ}
    {o : TangentOrientation I X (m + 1)} {o' : TangentOrientation I X' (m + 1)} {f : X → X'}
    {p : X} [(𝓝[≠] p).NeBot]
    (h : ∀ x ≠ p, ∀ (b : Module.Basis (Fin (m + 1)) ℝ (TangentSpace I x))
      (b' : Module.Basis (Fin (m + 1)) ℝ (TangentSpace I (f x))),
      (∀ i, b' i = mfderiv I I f x (b i)) →
        (b.orientation = o.toFun x ↔ b'.orientation = o'.toFun (f x))) :
    ∃ g : X → X', (∀ x ≠ p, g x = f x) ∧ o.IsPreservedBy o' g := by
  classical
  -- a map that agrees with `f` off `p` and is not continuous at `p`
  obtain ⟨g, hg, hgp⟩ : ∃ g : X → X', (∀ x ≠ p, g x = f x) ∧ ¬ ContinuousAt g p := by
    by_cases hf : ContinuousAt f p
    · obtain ⟨c, hc⟩ := exists_ne (f p)
      refine ⟨Function.update f p c, fun x hx => Function.update_of_ne hx _ _, fun hcont => hc ?_⟩
      have h1 : Filter.Tendsto f (𝓝[≠] p) (𝓝 c) := by
        have h2 : Filter.Tendsto (Function.update f p c) (𝓝[≠] p) (𝓝 c) := by
          have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
          rwa [Function.update_self] at this
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact Function.update_of_ne hx _ _
      exact tendsto_nhds_unique h1 (hf.tendsto.mono_left nhdsWithin_le_nhds)
    · exact ⟨f, fun _ _ => rfl, hf⟩
  refine ⟨g, hg, fun x b b' hb => ?_⟩
  by_cases hx : x = p
  · subst hx
    have hd : ¬ MDifferentiableAt I I g x := fun hd => hgp hd.continuousAt
    have h0 := hb 0
    rw [mfderiv_zero_of_not_mdifferentiableAt hd] at h0
    exact (b'.ne_zero 0 h0).elim
  · have heq : g =ᶠ[𝓝 x] f := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact hg y hy
    have key : ∀ (y : X') (_ : y = f x)
        (b' : Module.Basis (Fin (m + 1)) ℝ (TangentSpace I y)),
        (∀ i, b' i = mfderiv I I f x (b i)) →
          (b.orientation = o.toFun x ↔ b'.orientation = o'.toFun y) := by
      rintro _ rfl b' hb'
      exact h x hx b b' hb'
    refine key (g x) (hg x hx) b' fun i => ?_
    rw [hb i, heq.mfderiv_eq]
    rfl

/-- The clauses of the definition of a connected sum other than its two orientation
clauses, for given ball charts `β`, `β'` and maps `e`, `e'` into the sum. -/
def IsSumData (M : Cobordism Z Y₁) (N : Cobordism Y₀ Z') (K : Cobordism Y₀ Y₁)
    (β : EuclideanSpace ℝ (Fin (n + 1)) → M.W) (β' : EuclideanSpace ℝ (Fin (n + 1)) → N.W)
    (e : M.W → K.W) (e' : N.W → K.W) : Prop :=
  IsSmoothEmbedding (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ β ∧ IsOpen (range β) ∧
  IsSmoothEmbedding (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ β' ∧ IsOpen (range β') ∧
  IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
    (fun x : (⟨{β 0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens M.W) => e x) ∧
  IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
    (fun x : (⟨{β' 0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens N.W) => e' x) ∧
  e '' {β 0}ᶜ ∪ e' '' {β' 0}ᶜ = univ ∧ e '' {β 0}ᶜ ∩ e' '' {β' 0}ᶜ = e '' (β '' {0}ᶜ) ∧
  (∀ x ≠ 0, e (β x) = e' (β' ((‖x‖ ^ 2)⁻¹ • x))) ∧
  e ∘ M.inclOut = K.inclOut ∧ e' ∘ N.inclIn = K.inclIn

section Characters

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X X' : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I 1 X'] {m : ℕ}

/-- The map `f` preserves the orientations `o` and `o'` at every point other than
`p`. -/
def PreservedOff (o : TangentOrientation I X m) (o' : TangentOrientation I X' m) (f : X → X')
    (p : X) : Prop :=
  ∀ x ≠ p, ∀ (b : Module.Basis (Fin m) ℝ (TangentSpace I x))
    (b' : Module.Basis (Fin m) ℝ (TangentSpace I (f x))),
    (∀ i, b' i = mfderiv I I f x (b i)) →
      (b.orientation = o.toFun x ↔ b'.orientation = o'.toFun (f x))

/-- The chart `β` is positive for the orientation `o` at `x`: its differential at `x`
carries the standard basis of `ℝᵐ` to a positive basis of the tangent space at `β x`. -/
def IsPositiveAt (o : TangentOrientation I X m) (β : EuclideanSpace ℝ (Fin m) → X)
    (x : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ b : Module.Basis (Fin m) ℝ (TangentSpace I (β x)),
    (∀ i, b i = mfderiv (𝓡 m) I β x (EuclideanSpace.single i 1)) ∧
      b.orientation = o.toFun (β x)

/-- The charts `β` and `β'` have opposite orientation characters at the points that the
inversion in the unit sphere matches: at every `x ≠ 0`, either `β` is positive at `x` and `β'`
is negative at `x / ‖x‖²`, or `β` is negative at `x` and `β'` is positive at `x / ‖x‖²`.  A
chart is negative for an orientation when it is positive for the reversed orientation. -/
def OppositeCharts (o : TangentOrientation I X m) (o' : TangentOrientation I X' m)
    (β : EuclideanSpace ℝ (Fin m) → X) (β' : EuclideanSpace ℝ (Fin m) → X') : Prop :=
  ∀ x ≠ 0, (IsPositiveAt o β x ∧ IsPositiveAt o'.neg β' ((‖x‖ ^ 2)⁻¹ • x)) ∨
    (IsPositiveAt o.neg β x ∧ IsPositiveAt o' β' ((‖x‖ ^ 2)⁻¹ • x))

end Characters

/-- The two balls of a connected sum carry opposite orientations, as the source says of the ball
read as a bordism from the sphere to the empty manifold.  For all ball charts `β`, `β'` and maps
`e`, `e'` that satisfy the clauses of the definition, the chart `β` is positive at `x ≠ 0`
exactly when the chart `β'` is negative at `x / ‖x‖²`: the maps `e` and `e'` preserve
orientations, and the inversion, which matches the two punctured balls in the sum, reverses
them.  So this clause may be added to the definition without changing the notion. -/
theorem isConnectedSum_iff_oppositeCharts :
    IsConnectedSum M N K ↔ IsEmpty Z ∧ IsEmpty Z' ∧
      ∃ (β : EuclideanSpace ℝ (Fin (n + 1)) → M.W) (β' : EuclideanSpace ℝ (Fin (n + 1)) → N.W)
        (e : M.W → K.W) (e' : N.W → K.W), IsSumData M N K β β' e e' ∧
        M.orientation.IsPreservedBy K.orientation e ∧
        N.orientation.IsPreservedBy K.orientation e' ∧
        OppositeCharts M.orientation N.orientation β β' := by
  constructor
  · rintro ⟨hZ, hZ', β, β', e, e', hβ, hβo, hβ', hβo', he, he', hcov, hint, hglue, ho, ho', hout,
      hin⟩
    refine ⟨hZ, hZ', β, β', e, e', ⟨hβ, hβo, hβ', hβo', he, he', hcov, hint, hglue, hout, hin⟩,
      ho, ho', fun x hx => ?_⟩
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) =
        n + 1 := by simp
    obtain ⟨b, hb⟩ := hβ.exists_basis_mfderiv hdim x
    obtain ⟨b', hb'⟩ := hβ'.exists_basis_mfderiv hdim ((‖x‖ ^ 2)⁻¹ • x)
    have key := Manifold.orientation_eq_iff_ne_of_inversion_glue hβ hβ' he he' hglue ho ho' hx
      b b' hb hb'
    have := Module.Finite.of_basis b
    have := Module.Finite.of_basis b'
    by_cases hpos : b.orientation = M.orientation.toFun (β x)
    · exact Or.inl ⟨⟨b, hb, hpos⟩, b', hb', (Orientation.ne_iff_eq_neg _ _
        (Module.finrank_eq_card_basis b').symm).1 (key.1 hpos)⟩
    · exact Or.inr ⟨⟨b, hb, (Orientation.ne_iff_eq_neg _ _
        (Module.finrank_eq_card_basis b).symm).1 hpos⟩, b', hb',
        not_not.1 fun h => hpos (key.2 h)⟩
  · rintro ⟨hZ, hZ', β, β', e, e', ⟨hβ, hβo, hβ', hβo', he, he', hcov, hint, hglue, hout, hin⟩,
      ho, ho', -⟩
    exact ⟨hZ, hZ', β, β', e, e', hβ, hβo, hβ', hβo', he, he', hcov, hint, hglue, ho, ho', hout,
      hin⟩

/-- The reading of the orientation clauses at the centres is harmless.  The definition asks that
`e` and `e'` preserve orientations at every point, also at the centres `β 0` and `β' 0` of the
two balls, where `e` and `e'` are otherwise unconstrained.  Asking this only off the centres
gives the same notion: the centres are interior points, off the two ends, and the values of `e`
and `e'` there may be changed so that the two maps are not continuous at the centres, where then
nothing is asked. -/
theorem isConnectedSum_iff_preservedOff :
    IsConnectedSum M N K ↔ IsEmpty Z ∧ IsEmpty Z' ∧
      ∃ (β : EuclideanSpace ℝ (Fin (n + 1)) → M.W) (β' : EuclideanSpace ℝ (Fin (n + 1)) → N.W)
        (e : M.W → K.W) (e' : N.W → K.W), IsSumData M N K β β' e e' ∧
        PreservedOff M.orientation K.orientation e (β 0) ∧
        PreservedOff N.orientation K.orientation e' (β' 0) := by
  constructor
  · rintro ⟨hZ, hZ', β, β', e, e', hβ, hβo, hβ', hβo', he, he', hcov, hint, hglue, ho, ho', hout,
      hin⟩
    exact ⟨hZ, hZ', β, β', e, e', ⟨hβ, hβo, hβ', hβo', he, he', hcov, hint, hglue, hout, hin⟩,
      fun p _ => ho p, fun p _ => ho' p⟩
  · rintro ⟨hZ, hZ', β, β', e, e', ⟨hβ, hβo, hβ', hβo', he, he', hcov, hint, hglue, hout, hin⟩,
      ho, ho'⟩
    have hinj : Function.Injective β := hβ.isEmbedding.injective
    have hinj' : Function.Injective β' := hβ'.isEmbedding.injective
    -- the centres are not isolated
    have ht : Filter.Tendsto β (𝓝[≠] 0) (𝓝[≠] (β 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within β
        (hβ.isEmbedding.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun x hx h => hx (hinj h))
    have ht' : Filter.Tendsto β' (𝓝[≠] 0) (𝓝[≠] (β' 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within β'
        (hβ'.isEmbedding.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun x hx h => hx (hinj' h))
    have hne : (𝓝[≠] (β 0)).NeBot := ht.neBot
    have hne' : (𝓝[≠] (β' 0)).NeBot := ht'.neBot
    -- the sum has two points
    have hK : Nontrivial K.W := by
      obtain ⟨x, hx⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (n + 1)))
      have hx2 : (2 : ℝ) • x ≠ 0 := smul_ne_zero two_ne_zero hx
      refine ⟨⟨e (β x), e (β ((2 : ℝ) • x)), fun h => hx ?_⟩⟩
      have h1 := he.isEmbedding.injective (a₁ := ⟨β x, fun h => hx (hinj h)⟩)
        (a₂ := ⟨β ((2 : ℝ) • x), fun h => hx2 (hinj h)⟩) h
      have h2 : x = (2 : ℝ) • x := hinj (congrArg Subtype.val h1)
      rw [two_smul] at h2
      exact left_eq_add.1 h2
    -- the centres are off the ends
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) := by
      simp
    have hbd : ∀ y, M.inclOut y ≠ β 0 := fun y h =>
      hβ.notMem_boundary_of_finrank_eq (by simp) hdim 0
        (by rw [← h, ← M.range_union]; exact Or.inr ⟨y, rfl⟩)
    have hbd' : ∀ y, N.inclIn y ≠ β' 0 := fun y h =>
      hβ'.notMem_boundary_of_finrank_eq (by simp) hdim 0
        (by rw [← h, ← N.range_union]; exact Or.inl ⟨y, rfl⟩)
    obtain ⟨e₂, he₂, ho₂⟩ := exists_eq_off_isPreservedBy (o := M.orientation)
      (o' := K.orientation) ho
    obtain ⟨e₂', he₂', ho₂'⟩ := exists_eq_off_isPreservedBy (o := N.orientation)
      (o' := K.orientation) ho'
    have h1 : (fun x : (⟨{β 0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens M.W) => e x) =
        fun x : (⟨{β 0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens M.W) => e₂ x :=
      funext fun x => (he₂ x.1 x.2).symm
    have h1' : (fun x : (⟨{β' 0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens N.W) =>
        e' x) = fun x : (⟨{β' 0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens N.W) =>
        e₂' x := funext fun x => (he₂' x.1 x.2).symm
    have h2 : e₂ '' {β 0}ᶜ = e '' {β 0}ᶜ := image_congr fun x hx => he₂ x hx
    have h2' : e₂' '' {β' 0}ᶜ = e' '' {β' 0}ᶜ := image_congr fun x hx => he₂' x hx
    have h3 : e₂ '' (β '' {0}ᶜ) = e '' (β '' {0}ᶜ) := image_congr <| by
      rintro _ ⟨x, hx, rfl⟩
      exact he₂ _ fun h => hx (hinj h)
    refine ⟨hZ, hZ', β, β', e₂, e₂', hβ, hβo, hβ', hβo', h1 ▸ he, h1' ▸ he', ?_, ?_,
      fun x hx => ?_, ho₂, ho₂', funext fun y => ?_, funext fun y => ?_⟩
    · rw [h2, h2', hcov]
    · rw [h2, h2', h3, hint]
    · rw [he₂ _ fun h => hx (hinj h), he₂' _ fun h => (inversion_inversion hx).1 (hinj' h)]
      exact hglue x hx
    · exact (he₂ _ (hbd y)).trans (congrFun hout y)
    · exact (he₂' _ (hbd' y)).trans (congrFun hin y)

end ClosedOrientedManifold

end
