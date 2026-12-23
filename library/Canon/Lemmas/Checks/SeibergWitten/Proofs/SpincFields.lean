/-
Spin-c structures of closed oriented three-manifolds are classes of vector fields without zeros.
-/
import Canon.Lemmas.Checks.SeibergWitten.FieldBundle
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SmoothMember
import Canon.Lemmas.SeibergWitten.Chambers.OrthonormalFrame

/-!
# Spin-c structures and vector fields

On a closed connected oriented three-manifold the equivalence classes of spin-c structures, for any
metric, are the smooth Euler structures: the classes of vector fields without zeros, where two
fields are homologous when they are homotopic outside a point.  The first Chern class of the spinor
bundle is that of the planes orthogonal to the field, by
`Checks.SeibergWitten.SpincStructure.clifford_smul_I`.

## Main results

* `Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`: the bijection.
* `Checks.SeibergWitten.SpincStructure.eulerStructure S`: the class of the fields of `S`.
* `Checks.SeibergWitten.SpincStructure.eulerStructure_eq_conj_iff`: conjugate structures have
  opposite classes.
* `Checks.SeibergWitten.SpincStructure.eulerStructure_reverse`: so have the structures with the same
  spinors for the two orientations.
-/

open Bundle Set Module Manifold SeibergWitten
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SeibergWitten.SpincStructure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- The map from spin-c structures to smooth Euler structures, on a manifold with a positive
orthonormal frame. -/
theorem exists_smoothEulerStructure_of_frame
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    ∃ cl : SpincStructure g o → SmoothEulerStructure (𝓡 3) M,
      Function.Surjective cl ∧ (∀ S T, cl S = cl T ↔ S.IsEquivalent T) ∧
      ∀ S u (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) →
          (cl S = .mk u hu ↔ S.HasField u) := by
  choose cl hcl _ using fun S : SpincStructure g o =>
    (S.isSpinorBundle he hg ho).existsUnique_smoothEulerStructure he
  have hcl' : ∀ S u (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) →
        (cl S = .mk u hu ↔ S.HasField u) := fun S u hu hs => by
    rw [S.hasField_iff he hg ho hs hu.2.1, ← hcl S u hu hs, eq_comm]
  refine ⟨cl, fun s => ?_, fun S T => ?_, hcl'⟩
  · obtain ⟨u, hu, hs, rfl⟩ := FurtherProofs.MonopoleKnot.exists_contMDiff_mk_eq he s
    have hn : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => direction he u x k := fun k =>
      (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ).contMDiff.comp
        (contMDiff_direction he u hs hu.2.1)
    have h1 : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
      (eq_smul_direction he hg u x (hu.2.1 x)).1
    exact ⟨FieldBundle.spincStructure hn h1 he hg ho, (hcl' _ u hu hs).2
      (hasField_of_direction he _ hg hu.2.1 (FieldBundle.contMDiff_unitSection hn h1)
        (FieldBundle.unitSection_ne_zero hn h1) (FieldBundle.clifford_unitSection hn h1 he))⟩
  · obtain ⟨u, hu, hs, h⟩ := FurtherProofs.MonopoleKnot.exists_contMDiff_mk_eq he (cl S)
    refine ⟨fun hST => ?_, fun hST => ?_⟩
    · obtain ⟨Φ, hΦ⟩ := (hcl S u hu hs).1 h
      obtain ⟨Ψ, hΨ⟩ := (hcl T u hu hs).1 (h.trans hST)
      exact isEquivalent_of_isFrameModel he hΦ hΨ
    · exact h.symm.trans ((hcl' T u hu hs).2
        (((hcl' S u hu hs).1 h.symm).of_isEquivalent hST)).symm

/-- A closed connected oriented Riemannian three-manifold has a positive orthonormal frame. -/
theorem exists_frame [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
        ∀ x, ((he.toBasisAt (mem_univ x)).reindex
          (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := by
  obtain ⟨e, he, ho⟩ := FloerAnalysis.SpinPairing.exists_positive_frame o
  exact exists_orthonormal_frame_orientation g o he ho

/-- **Spin-c structures are smooth Euler structures.**  On a closed connected oriented Riemannian
three-manifold there is exactly one bijection from the equivalence classes of spin-c structures to
the smooth Euler structures for which the class of a structure `S` goes to the class of a smooth
vector field `u` when `u` belongs to `S`, and only then. -/
theorem existsUnique_equiv_smoothEulerStructure [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (o : Manifold.Orientation (𝓡 3) M) :
    ∃! Φ : Quotient (setoid g o) ≃ SmoothEulerStructure (𝓡 3) M,
      ∀ S u (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) →
          (Φ (Quotient.mk _ S) = .mk u hu ↔ S.HasField u) := by
  obtain ⟨e, he, hg, ho⟩ := exists_frame g o
  obtain ⟨cl, hsurj, hcl, hfield⟩ := exists_smoothEulerStructure_of_frame he hg ho
  let Φ : Quotient (setoid g o) ≃ SmoothEulerStructure (𝓡 3) M := .ofBijective
    (Quotient.lift cl fun S T h => (hcl S T).2 h)
    ⟨fun a b => Quotient.inductionOn₂ a b fun S T h => Quotient.sound ((hcl S T).1 h),
      fun s => (hsurj s).imp' (Quotient.mk _) fun _ h => h⟩
  refine ⟨Φ, hfield, fun Ψ hΨ => Equiv.ext fun a => Quotient.inductionOn a fun S => ?_⟩
  obtain ⟨u, hu, hs, h⟩ := FurtherProofs.MonopoleKnot.exists_contMDiff_mk_eq he (cl S)
  exact ((hΨ S u hu hs).2 ((hfield S u hu hs).1 h.symm)).trans h

section EulerStructure

variable [ConnectedSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The smooth Euler structure of a spin-c structure: the class of the vector fields that belong
to it. -/
def eulerStructure (S : SpincStructure g o) : SmoothEulerStructure (𝓡 3) M :=
  (existsUnique_equiv_smoothEulerStructure g o).choose (Quotient.mk _ S)

/-- It is the class of every smooth field that belongs to the structure, and of no other. -/
theorem eulerStructure_eq_mk_iff (S : SpincStructure g o) {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) :
    S.eulerStructure = .mk u hu ↔ S.HasField u :=
  (existsUnique_equiv_smoothEulerStructure g o).choose_spec.1 S u hu hs

/-- Equivalent structures are those with the same class. -/
theorem eulerStructure_eq_iff {S T : SpincStructure g o} :
    S.eulerStructure = T.eulerStructure ↔ S.IsEquivalent T :=
  (Equiv.apply_eq_iff_eq _).trans Quotient.eq

/-- Every smooth Euler structure is that of a spin-c structure. -/
theorem surjective_eulerStructure :
    Function.Surjective (eulerStructure : SpincStructure g o → SmoothEulerStructure (𝓡 3) M) :=
  (Equiv.surjective _).comp Quotient.mk_surjective

/-- Some smooth vector field belongs to the structure. -/
theorem exists_hasField (S : SpincStructure g o) :
    ∃ (u : (x : M) → TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) ∧
        S.HasField u ∧ S.eulerStructure = .mk u hu := by
  obtain ⟨e, he, -⟩ := exists_frame g o
  obtain ⟨u, hu, hs, h⟩ := FurtherProofs.MonopoleKnot.exists_contMDiff_mk_eq he S.eulerStructure
  exact ⟨u, hu, hs, (S.eulerStructure_eq_mk_iff hu hs).1 h.symm, h.symm⟩

variable [SecondCountableTopology M]

/-- Conjugate structures are those with opposite classes. -/
theorem eulerStructure_eq_conj_iff {S T : SpincStructure g o} :
    T.eulerStructure = S.eulerStructure.conj ↔ S.IsConjugate T := by
  obtain ⟨e, he, hg, ho⟩ := exists_frame g o
  obtain ⟨u, hu, hs, hS, h⟩ := S.exists_hasField
  rw [h, SmoothEulerStructure.conj_mk_eq_mk_neg, T.eulerStructure_eq_mk_iff hu.neg hs.neg_section]
  refine ⟨fun hT => ?_, hS.neg_of_isConjugate⟩
  obtain ⟨Φ, hΦ⟩ := (S.hasField_iff he hg ho hs hu.2.1).1 hS
  obtain ⟨Ψ, hΨ⟩ := (T.hasField_iff he hg ho hs.neg_section hu.neg.2.1).1 hT
  exact isConjugate_of_isFrameModel he hΦ hΨ

/-- With the opposite orientation of the manifold a spin-c structure has the opposite class. -/
theorem eulerStructure_reverse (S : SpincStructure g o) :
    S.reverse.eulerStructure = S.eulerStructure.conj := by
  obtain ⟨u, hu, hs, hS, h⟩ := S.exists_hasField
  rw [h, SmoothEulerStructure.conj_mk_eq_mk_neg, eulerStructure_eq_mk_iff _ hu.neg hs.neg_section]
  exact hS.reverse

end EulerStructure

end Checks.SeibergWitten.SpincStructure
