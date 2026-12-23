/-
The sum of a filling and gauge changes of its degrees.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.VertexGauge
import Canon.Lemmas.HQFT.StateSum.Degree

/-!
# Gauge changes of the degrees of a filling

The value of a filling is a sum whose weights depend on flat degrees of its edges.  A gauge that
is trivial on the bases is a product of gauges at single vertices; so if none of these changes the
sum, neither does the gauge.

## Main definitions

* `HQFT.StateSum.Filling.degSum`: the sum of a filling at given degrees of its edges.

## Main results

* `HQFT.StateSum.Filling.degSum_gaugeDeg`: gauges trivial on the bases keep the sum, given the
  invariance under gauges at single interior vertices.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open StateSum (gaugeDeg IsFlatOn)
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} (φ : FundamentalGroup.Concat X x ≃* G)
  (R : Reps k γ) (F : Filling W m₀ m₁)

namespace Filling

open Classical in
/-- The weights of the labels at the pair `(u, v)` if it has the degree `g`. -/
def edgeWeightAt (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (u v : Fin F.T.numVertices) (g : G) :
    R.Label → k :=
  Function.extend
    (fun e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge => (F.ι₀ e.1.1, F.ι₀ e.1.2))
    (fun e j => if j = m₀.label φ R c₀.1 e then 1 else 0)
    (Function.extend
      (fun e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge => (F.ι₁ e.1.1, F.ι₁ e.1.2))
      (fun e j => if j = m₁.label φ R c₁.1 e then R.weight j else 0)
      (fun _ j => if j.1 = g then R.weight j else 0)) (u, v)

/-- The weights of a filling are those at its degrees. -/
theorem edgeWeightAt_deg (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (u v : Fin F.T.numVertices) :
    F.edgeWeightAt φ R c₀ c₁ u v (F.deg φ u v) = F.edgeWeight φ R c₀ c₁ u v := by
  classical
  unfold edgeWeightAt edgeWeight
  simp only [Function.extend_def]

/-- The state sum of a filling at the degrees `h` of its edges. -/
def degSum (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R)
    (h : Fin F.T.numVertices → Fin F.T.numVertices → G) : k :=
  _root_.StateSum.positionalSum R.gp R.gn ∅
    (fun a b => F.edgeWeightAt φ R c₀ c₁ a b (h a b)) (F.triangleWeight φ R c₀ c₁)
    F.T.complex.toPreAbstractSimplicialComplex (F.T.signedOrderings fun s => -F.sign s)

/-- The value of a filling is a multiple of its sum at its degrees. -/
theorem value_eq_degSum (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) :
    F.value φ R c₁ c₀ =
      (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ (F.T.numVertices - m₀.T.numVertices) *
        F.degSum φ R c₀ c₁ (F.deg φ) := by
  simp only [value, degSum, edgeWeightAt_deg]

/-- The degrees of a filling are flat on its simplices. -/
theorem isFlatOn_deg {f : Finset (Fin F.T.numVertices)} (hf : f ∈ F.T.faces) :
    IsFlatOn (F.deg φ) f := fun _ ha _ hb _ hc =>
  edgeDegree_trans φ F.T W.charMap F.path (F.T.down_closed f hf _
    (Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.2 hc)))
    (Finset.insert_nonempty _ _))

/-- If gauges at single interior vertices do not change the sum of flat degrees, then no gauge
that is trivial on the bases does. -/
theorem degSum_gaugeDeg {c₀ : m₀.Col φ R} {c₁ : m₁.Col φ R}
    {l : Fin F.T.numVertices → G} (h₀ : ∀ v, l (F.ι₀ v) = 1) (h₁ : ∀ v, l (F.ι₁ v) = 1)
    {h : Fin F.T.numVertices → Fin F.T.numVertices → G}
    (hvert : ∀ v, v ∉ Set.range F.ι₀ → v ∉ Set.range F.ι₁ → ∀ h', (∀ f ∈ F.T.faces, IsFlatOn h' f) →
      (∀ a b, a ∈ Set.range F.ι₀ ∪ Set.range F.ι₁ → b ∈ Set.range F.ι₀ ∪ Set.range F.ι₁ →
        h' a b = h a b) →
      ∀ g, F.degSum φ R c₀ c₁ (gaugeDeg (Function.update 1 v g) h') = F.degSum φ R c₀ c₁ h')
    (hh : ∀ f ∈ F.T.faces, IsFlatOn h f) :
    F.degSum φ R c₀ c₁ (gaugeDeg l h) = F.degSum φ R c₀ c₁ h := by
  classical
  suffices key : ∀ s : Finset (Fin F.T.numVertices),
      F.degSum φ R c₀ c₁ (gaugeDeg (fun v => if v ∈ s then l v else 1) h) =
        F.degSum φ R c₀ c₁ h by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact congrArg _ (funext₂ fun a b => by simp [gaugeDeg])
  | @insert v s hvs ih =>
    by_cases hv : l v = 1
    · have : (fun u => if u ∈ insert v s then l u else 1) = fun u => if u ∈ s then l u else 1 := by
        funext u
        rcases eq_or_ne u v with rfl | hu <;> simp [*]
      rw [this, ih]
    · have hsplit : gaugeDeg (fun u => if u ∈ insert v s then l u else 1) h =
          gaugeDeg (Function.update 1 v (l v))
            (gaugeDeg (fun u => if u ∈ s then l u else 1) h) := by
        have hu : ∀ u, (if u ∈ insert v s then l u else 1) =
            Function.update (1 : Fin F.T.numVertices → G) v (l v) u *
              (if u ∈ s then l u else 1) := fun u => by
          rcases eq_or_ne u v with rfl | hu <;> simp [*]
        funext a b
        simp only [gaugeDeg, hu]
        group
      rw [hsplit, hvert v (fun ⟨u, hu⟩ => hv (hu ▸ h₀ u)) (fun ⟨u, hu⟩ => hv (hu ▸ h₁ u)) _
        (fun f hf => (hh f hf).gaugeDeg _) (fun a b ha hb => ?_), ih]
      have hone : ∀ c ∈ Set.range F.ι₀ ∪ Set.range F.ι₁, (if c ∈ s then l c else 1) = 1 := by
        rintro c (⟨c, rfl⟩ | ⟨c, rfl⟩) <;> simp [h₀, h₁]
      exact _root_.StateSum.gaugeDeg_of_eq_one _ (hone a ha) (hone b hb)

end Filling

end HQFT.StateSum

end
