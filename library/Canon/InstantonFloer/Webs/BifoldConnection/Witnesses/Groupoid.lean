/-
The groupoids of marked connections and of connections marked by a bundle.
-/
import Canon.InstantonFloer.Webs.BifoldConnection.Witnesses.Determined
import Mathlib.CategoryTheory.Groupoid

/-!
# The groupoid of marked connections

Marked connections and their isomorphisms form a groupoid, and so do the triples `(E, A, σ)` of
Kronheimer and Mrowka, the connections marked by a bundle.  The two groupoids are equivalent.

## Main results

* `InstantonWeb.BundleMarking.nonempty_equivalence`: the equivalence.
-/

open scoped Manifold ContDiff Quaternion
open Set Module CategoryTheory GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (isBundleIso_star isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame (unit_mul_star lifts_mul)

noncomputable section

namespace InstantonWeb.BundleMarking

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A} {T U w : Set M}
  {τ τ' : FrameZeroForm A} {g g' : A.Index → Coord n → ℍ[ℝ]}

/-- Whether a section lies over an automorphism depends on its values over the set. -/
theorem IsSpinSection.congr (h : IsSpinSection P T τ g)
    (e : ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ T → τ i x = τ' i x) :
    IsSpinSection P T τ' g :=
  ⟨h.continuousOn, fun i x hx hm => e i x hx hm ▸ h.liftsRotation i x hx hm, h.mul_eq⟩

/-- The identity is given by the section `1`. -/
theorem isSpinSection_one : IsSpinSection P T (fun _ _ => 1) fun _ _ => 1 :=
  ⟨fun _ => continuousOn_const, fun _ _ _ _ => FlatModel.liftsRotation_one,
    fun _ _ _ _ _ _ _ _ _ _ => by simp⟩

/-- The product of two sections gives the composite. -/
theorem IsSpinSection.mul (h : IsSpinSection P T τ g) (h' : IsSpinSection P T τ' g') :
    IsSpinSection P T (fun i x => τ i x * τ' i x) fun i x => g i x * g' i x :=
  ⟨fun i => (h.continuousOn i).mul (h'.continuousOn i), fun i x hx hm =>
    lifts_mul (h.liftsRotation i x hx hm) (h'.liftsRotation i x hx hm),
    fun i j x y hx hy e hm q hq => by
      rw [← mul_assoc, h.mul_eq i j x y hx hy e hm q hq, mul_assoc,
        h'.mul_eq i j x y hx hy e hm q hq, mul_assoc]⟩

/-- The conjugate of a section gives the inverse. -/
theorem IsSpinSection.star (h : IsSpinSection P T τ g)
    (hτ : ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ T → IsRotation (τ i x)) :
    IsSpinSection P T (fun i x => Star.star (τ i x)) fun i x => Star.star (g i x) := by
  refine ⟨fun i => (h.continuousOn i).star, fun i x hx hm =>
    BifoldConnection.liftsRotation_star (hτ i x hx hm) (h.liftsRotation i x hx hm),
    fun i j x y hx hy e hm q hq => ?_⟩
  have hi := unit_mul_star (h.liftsRotation i x hx hm).1
  have hj := unit_mul_star (h.liftsRotation j y hy (e ▸ hm)).1
  calc q * Star.star (g i x)
      = Star.star (g j y) * (g j y * q) * Star.star (g i x) := by rw [← mul_assoc, hj.2, one_mul]
    _ = Star.star (g j y) * q := by
      rw [← h.mul_eq i j x y hx hy e hm q hq, ← mul_assoc, mul_assoc, hi.1, mul_one]

/-- A type whose isomorphisms are rotations of the frames over the charts is a groupoid.  Off the
charts the rotations are trivial. -/
abbrev groupoidOf {X : Type*} (R : X → X → FrameZeroForm A → Prop)
    (hr : ∀ c c' τ, R c c' τ → ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x))
    (h1 : ∀ c, R c c fun _ _ => 1)
    (h2 : ∀ c c' c'' τ τ', R c c' τ → R c' c'' τ' → R c c'' fun i x => τ' i x * τ i x)
    (h3 : ∀ c c' τ, R c c' τ → R c' c fun i x => Star.star (τ i x)) : Groupoid X where
  Hom c c' := {τ : FrameZeroForm A // R c c' τ ∧ ∀ i, ∀ x ∉ A.domain i, τ i x = 1}
  id c := ⟨fun _ _ => 1, h1 c, fun _ _ _ => rfl⟩
  comp f f' := ⟨fun i x => f'.1 i x * f.1 i x, h2 _ _ _ _ _ f.2.1 f'.2.1, fun i x hx => by
    simp only [f.2.2 i x hx, f'.2.2 i x hx, one_mul]⟩
  id_comp f := Subtype.ext (funext₂ fun _ _ => mul_one _)
  comp_id f := Subtype.ext (funext₂ fun _ _ => one_mul _)
  assoc f f' f'' := Subtype.ext (funext₂ fun _ _ => (mul_assoc _ _ _).symm)
  inv f := ⟨fun i x => Star.star (f.1 i x), h3 _ _ _ f.2.1, fun i x hx => by
    simp only [f.2.2 i x hx, star_one]⟩
  inv_comp f := Subtype.ext (funext₂ fun i x => by
    by_cases hx : x ∈ A.domain i
    · exact mul_star_of_isRotation (hr _ _ _ f.2.1 i x hx)
    · show f.1 i x * Star.star (f.1 i x) = 1
      rw [f.2.2 i x hx, star_one, one_mul])
  comp_inv f := Subtype.ext (funext₂ fun i x => by
    by_cases hx : x ∈ A.domain i
    · exact (hr _ _ _ f.2.1 i x hx).1
    · show Star.star (f.1 i x) * f.1 i x = 1
      rw [f.2.2 i x hx, star_one, one_mul])

/-- Marked connections and their isomorphisms. -/
instance : Groupoid (MarkedConnection A U w) :=
  groupoidOf MarkedConnection.IsIso (fun _ _ _ h => h.1.2.1) BifoldConnection.isIso_refl
    (fun _ _ _ _ _ => BifoldConnection.isIso_trans) fun _ _ _ => BifoldConnection.isIso_symm

/-- The triples `(E, A, σ)` and their isomorphisms. -/
instance : Groupoid (Connection P U) :=
  groupoidOf Connection.IsIso (fun _ _ _ h => h.1.2.1)
    (fun c => ⟨BifoldConnection.isBundleIso_refl _, BifoldConnection.carries_refl _, _,
      isSpinSection_one.congr fun i x hx hm => by
        rw [mul_one, (c.isIsoOver.isRotation i x hx hm).1]⟩)
    (fun c c' c'' τ τ' h h' => ⟨BifoldConnection.isBundleIso_trans h.1 h'.1,
      BifoldConnection.carries_trans h.1.1 h'.1.1 h.2.1 h'.2.1, _,
      (h'.2.2.choose_spec.mul h.2.2.choose_spec).congr fun i x hx hm => by
        simp only [mul_assoc]
        rw [← mul_assoc (c'.marking i x), mul_star_of_isRotation (c'.isIsoOver.isRotation i x hx hm),
          one_mul]⟩)
    fun c c' τ h => ⟨isBundleIso_star h.1,
      BifoldConnection.carries_symm h.1.1 h.1.2.1 h.2.1, _,
      (h.2.2.choose_spec.star fun i x hx hm => isRotation_mul (isRotation_mul
        (isRotation_star (c'.isIsoOver.isRotation i x hx hm)) (h.1.2.1 i x hx.1))
        (c.isIsoOver.isRotation i x hx hm)).congr fun i x _ _ => by
        simp only [star_mul, star_star, mul_assoc]⟩

end

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] {S : Set M}
  {A : BifoldAtlas n I M S} {P : BifoldBundle A} {U w : Set M}

/-- **Marked connections are the triples `(E, A, σ)`.**  If the marking bundle has a lift with
monodromy `-1` around `w`, then the groupoid of the connections marked by it is equivalent to that
of the marked connections by `(U, w)`, in dimension at most three, and in dimension four if no part
of the marked region but the empty one is compact and open. -/
theorem nonempty_equivalence (hE : finrank ℝ E < 4 ∨
      finrank ℝ E = 4 ∧ ∀ K ⊆ U \ S, IsCompact K → IsOpen K → K = ∅)
    {L : SpinLift P (U \ (S ∪ w))} (hL : L.IsMarking U w) :
    Nonempty (Connection P U ≌ MarkedConnection A U w) := by
  obtain ⟨F, -, hF, hs⟩ := exists_markedConnection_surjective hE hL
  let G : Connection P U ⥤ MarkedConnection A U w :=
    { obj := F
      map := fun {c c'} f => ⟨f.1, (hF c c' f.1).2 f.2.1, f.2.2⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have : G.Faithful := ⟨fun {c c'} f f' h => Subtype.ext (congrArg (fun f => f.1) h)⟩
  have : G.Full := ⟨fun {c c'} f => ⟨⟨f.1, (hF c c' f.1).1 f.2.1, f.2.2⟩, rfl⟩⟩
  have : G.EssSurj := ⟨fun c => ⟨(hs c).choose,
    ⟨(Groupoid.isoEquivHom _ _).symm ⟨fun _ _ => 1, (hs c).choose_spec, fun _ _ _ => rfl⟩⟩⟩⟩
  have : G.IsEquivalence := {}
  exact ⟨G.asEquivalence⟩

end InstantonWeb.BundleMarking
