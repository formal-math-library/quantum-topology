import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.Lemmas.FoundationalLemmas.GeneratedSubspectrum

/-!
# Twisted half-smash products of spectra exist

For a space `T` over `ℒ(n)` and a property `Q` of the maps `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y`, the points
`(t; x₁, …, xₙ)`, for `t ∈ T` and points `xᵢ` of `Xᵢ`, generate a spectrum through which every map
with the property factors uniquely. When every map has the property this spectrum is the twisted
half-smash product `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ)`; when a group acts and the property is invariance, it is the
spectrum of orbits.

## Main results

* `ComplementaryLemmas.GeneratedPower.unit`: the map of `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ)` to this spectrum.
* `ComplementaryLemmas.GeneratedPower.existsUnique_hom`: the factorisation.
* `ComplementaryLemmas.SmashFamily.exists_universal`: the twisted half-smash product.
-/

universe u

open CategoryTheory CoordinateFree FoundationalLemmas Topology
open CoordinateFree.IndexingSet (imageLevel)

noncomputable section

namespace ComplementaryLemmas

namespace GeneratedPower

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {T : Type u}
  [TopologicalSpace T] {n : ℕ} (ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U))
  (X : Fin n → Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U))

/-- The points `(t; x₁, …, xₙ)` at the level `W`. -/
structure Generator (W : (IndexingSet.univ : IndexingSet U)) where
  /-- The point of `T`. -/
  op : T
  /-- The levels of the points. -/
  level : Fin n → (IndexingSet.univ : IndexingSet U)
  level_eq : W.1 = (imageLevel (ξ op) level).1
  /-- The points. -/
  point : ∀ i, (X i).space (level i)

variable (Q : ∀ Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U),
  SmashFamily ξ X Y.obj → Prop)

/-- The families given by a map `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` with the property `Q`. -/
def IsFamily (Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U))
    (φ : ∀ W, Generator ξ X W → Y.obj.space W) : Prop :=
  ∃ θ, Q Y θ ∧ ∀ W g, φ W g = θ.map g.op g.level W g.level_eq g.point

/-- The map of `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ)` to the spectrum that its points generate. -/
def unit : SmashFamily ξ X (GeneratedSubspectrum.generated (IsFamily ξ X Q)).obj where
  map c V W hW x := GeneratedSubspectrum.unit (IsFamily ξ X Q) W ⟨c, V, hW, x⟩
  map_base c V W hW x i hx := Subtype.ext (funext fun k => by
    obtain ⟨θ, -, hθ⟩ := k.property
    exact (hθ W ⟨c, V, hW, x⟩).trans (θ.map_base c V W hW x i hx))
  map_structureMap c V V' hV W W' hW hW' h x a b hb := Subtype.ext (funext fun k => by
    obtain ⟨θ, -, hθ⟩ := k.property
    exact (hθ W' ⟨c, V', hW', _⟩).trans ((θ.map_structureMap c V V' hV W W' hW hW' h x a b hb).trans
      (congrArg (fun y => k.spectrum.obj.structureMap W W' h (y, OnePoint.some b))
        (hθ W ⟨c, V, hW, x⟩).symm)))
  continuous_map P _ _ _ c V W hW x := by
    refine continuous_induced_rng.2 (continuous_pi fun k : GeneratedSubspectrum.Pattern _ => ?_)
    obtain ⟨θ, -, hθ⟩ := k.property
    refine (θ.continuous_map P c V W hW x).congr fun q => ?_
    induction q using OnePoint.rec with
    | infty => rfl
    | coe p =>
      exact congrArg (fun y => k.spectrum.obj.structureMap
        (imageLevel (ξ (c p.1.1)) V) W (hW p.1.1)
          (y, OnePoint.some ⟨p.1.2, p.1.2.2, p.2⟩)) (hθ _ ⟨c p.1.1, V, rfl, x p.1.1⟩).symm

variable {ξ X Q}

/-- Two products of points are equal if they have equal images under every map with the property. -/
theorem unit_map_eq {W : (IndexingSet.univ : IndexingSet U)} {c c' V V' h h' x x'}
    (H : ∀ Y θ, Q Y θ → θ.map c V W h x = θ.map c' V' W h' x') :
    (unit ξ X Q).map c V W h x = (unit ξ X Q).map c' V' W h' x' :=
  Subtype.ext (funext fun k => by
    obtain ⟨θ, hQ, hθ⟩ := k.property
    exact (hθ W ⟨c, V, h, x⟩).trans ((H _ θ hQ).trans (hθ W ⟨c', V', h', x'⟩).symm))

/-- Every map `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` with the property factors uniquely. -/
theorem existsUnique_hom {Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
    {g : SmashFamily ξ X Y.obj} (hg : Q Y g) :
    ∃! φ : GeneratedSubspectrum.generated (IsFamily ξ X Q) ⟶ Y, ∀ c V W h x,
      φ.hom.map W ((unit ξ X Q).map c V W h x) = g.map c V W h x := by
  let ψ (W) (p : Generator ξ X W) : Y.obj.space W := g.map p.op p.level W p.level_eq p.point
  have hψ : IsFamily ξ X Q Y ψ := ⟨g, hg, fun _ _ => rfl⟩
  refine ⟨GeneratedSubspectrum.descend ψ hψ, fun c V W h x =>
    GeneratedSubspectrum.descend_unit ψ hψ W ⟨c, V, h, x⟩, fun φ hφ =>
      GeneratedSubspectrum.hom_ext _ fun W p => ?_⟩
  exact (hφ p.op p.level W p.level_eq p.point).trans
    (GeneratedSubspectrum.descend_unit ψ hψ W p).symm

end GeneratedPower

/-- The twisted half-smash product of spectra exists: there is a spectrum with a map from
`T ⋉ (X₁ ∧ ⋯ ∧ Xₙ)` through which every such map factors uniquely. -/
theorem SmashFamily.exists_universal {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {T : Type u} [TopologicalSpace T] {n : ℕ}
    (ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U))
    (X : Fin n → Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)) :
    ∃ (Z : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)) (θ : SmashFamily ξ X Z.obj),
      ∀ (Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)) (g : SmashFamily ξ X Y.obj),
        ∃! φ : Z ⟶ Y, ∀ t V W h x, φ.hom.map W (θ.map t V W h x) = g.map t V W h x :=
  ⟨_, GeneratedPower.unit ξ X fun _ _ => True, fun _ _ =>
    GeneratedPower.existsUnique_hom trivial⟩

end ComplementaryLemmas

end
