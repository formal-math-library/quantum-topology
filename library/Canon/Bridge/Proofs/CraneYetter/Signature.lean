import Canon.Bridge.Proofs.CraneYetter.Manifold
import Canon.Lemmas.Inertia.CommonPullback
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Triangulation.CocycleExtension
import Canon.Other.Proofs.Manifold.Triangulation.Signature
import Canon.StateSum.ManifoldInvariant

/-!
# The signature of a triangulated 4-manifold is that of its simplicial cup form

A singular 2-cocycle restricts to a simplicial cocycle on the triangles, every simplicial cocycle
is such a restriction, and on the chain `∑ sign Δ • Δ` the singular cup square is the simplicial
one. So the intersection form of a closed 4-manifold and the cup form of an oriented
triangulation, whose chain is a fundamental cycle, have a common pull-back along surjections,
hence the same signature.

## Main results

* `CraneYetter.Bridge.eq_signature_of_isSignature`: the signature of a closed oriented
  4-manifold is the signature of the combinatorial manifold of such a triangulation.
-/

namespace CraneYetter.Bridge

open CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Manifold

section Restriction

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- A simplex pulled back along a map of the simplex category is the simplex of the triangulation
with those vertices. -/
theorem map_toSSet {p n : ℕ} (s : T.Simplex n) (f : ⦋p⦌ ⟶ ⦋n⦌) (t : T.Simplex p)
    (h : ∀ i, t.vertex i = s.vertex (f.toOrderHom i)) :
    (TopCat.toSSet.obj (TopCat.of X)).map f.op s.toSSet = t.toSSet := by
  refine SingularSimplex.ext_toMap fun z => ?_
  rw [Manifold.IntersectionForm.toMap_map]
  have hv : (t.vertex : Fin (p + 1) → Fin T.numVertices) = s.vertex ∘ f.toOrderHom := funext h
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  change ((stdSimplex.map s.vertex (stdSimplex.map f.toOrderHom z) : stdSimplex ℝ _) : _ → ℝ) =
    (stdSimplex.map t.vertex z : stdSimplex ℝ _)
  rw [hv]
  exact congrArg _ (stdSimplex.map_comp_apply f.toOrderHom s.vertex z)

/-- A face of a simplex of the ordered complex is the face of the simplex of the triangulation. -/
theorem simplexEquiv_face {n : ℕ} (s : (orderedComplex T).Simplex (n + 1)) (i : Fin (n + 2)) :
    simplexEquiv T n (s.face i) = (simplexEquiv T (n + 1) s).face i := by
  refine Subtype.ext ((s.vertices_face i).trans ?_)
  rw [← vertex_simplexEquiv s i]
  rfl

/-- The values of a singular cochain on the simplices of the ordered complex. -/
noncomputable def restriction (n : ℕ) :
    singularCochain X ℝ n →ₗ[ℝ] ((orderedComplex T).Simplex n → ℝ) :=
  LinearMap.funLeft ℝ ℝ fun s => (simplexEquiv T n s).toSSet

/-- Restriction commutes with the coboundaries. -/
theorem simplicialCoboundary_restriction (n : ℕ) (φ : singularCochain X ℝ n) :
    (orderedComplex T).simplicialCoboundary ℝ n (restriction n φ) =
      restriction (n + 1) (singularCoboundary ℝ X ℝ n φ) := by
  funext s
  change ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * φ (simplexEquiv T n (s.face i)).toSSet =
    singularCoboundary ℝ X ℝ n φ (simplexEquiv T (n + 1) s).toSSet
  rw [singularCoboundary_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [simplexEquiv_face, ← TriangulationB.Simplex.toSSet_δ, zsmul_eq_mul]
  push_cast
  rfl

/-- Every simplicial cocycle is the restriction of a singular cocycle. -/
theorem exists_restriction_eq (n : ℕ) (a : (orderedComplex T).Simplex (n + 1) → ℝ)
    (ha : (orderedComplex T).simplicialCoboundary ℝ (n + 1) a = 0) :
    ∃ φ : singularCochain X ℝ (n + 1),
      singularCoboundary ℝ X ℝ (n + 1) φ = 0 ∧ restriction (n + 1) φ = a := by
  obtain ⟨φ, hφ, hφa⟩ := T.exists_singularCocycle_apply_toSSet_eq
    (a ∘ (simplexEquiv T (n + 1)).symm) fun s => by
      obtain ⟨s', rfl⟩ := (simplexEquiv T (n + 2)).surjective s
      have h := congrFun ha s'
      simp only [Function.comp_apply, ← simplexEquiv_face, Equiv.symm_apply_apply]
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zsmul_eq_mul]
      push_cast
      rfl
  refine ⟨φ, ?_, funext fun s => (hφa _).trans (congrArg a (Equiv.symm_apply_apply _ _))⟩
  rw [← hφ]
  funext σ
  simp only [singularCoboundary_apply_eq_sum]

/-- On the chain of an oriented triangulation, the cup product is the simplicial one. -/
theorem linearCombination_cochainCup_singularChain (o : T.Orientation 4)
    (φ ψ : singularCochain X ℝ 2) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ ψ) o.singularChain =
      (orderedComplex T).cupPairing (fun ξ => o.sign (simplexEquiv T 4 ξ))
        (restriction 2 φ) (restriction 2 ψ) := by
  rw [TriangulationB.Orientation.singularChain, map_sum]
  refine (Fintype.sum_equiv (simplexEquiv T 4) _ _ fun t => ?_).symm
  rw [Finsupp.linearCombination_single, zsmul_eq_mul, cochainCup_apply]
  have key : ∀ (i j l : Fin 5) (h : i < j ∧ j < l) (f : ⦋2⦌ ⟶ ⦋4⦌),
      (∀ m, f.toOrderHom m = ![i, j, l] m) →
        (TopCat.toSSet.obj (TopCat.of X)).map f.op (simplexEquiv T 4 t).toSSet =
          (simplexEquiv T 2 (t.triangle i j l h)).toSSet := fun i j l h f hf =>
    map_toSSet _ f _ fun m => by
      rw [vertex_simplexEquiv, vertex_simplexEquiv, hf]
      fin_cases m <;> rfl
  rw [key 0 1 2 (by decide) (frontFace 2 (2 + 2)) (by decide),
    key 2 3 4 (by decide) (backFace 2 (2 + 2)) (by decide)]
  rfl

end Restriction

section Signature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  [T2Space W] [CompactSpace W] [BoundarylessManifold J W] {o : Manifold.Orientation J W}

/-- **The signature of a closed oriented 4-manifold is the signature of the combinatorial manifold
of a triangulation whose signs give a fundamental cycle.** -/
theorem eq_signature_of_isSignature {T : TriangulationB W}
    (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) {oT : T.Orientation 4}
    (hoT : Manifold.IsFundamentalCycle o oT.singularChain) {s : ℤ}
    (hs : Manifold.IsSignature 1 o s) :
    s = (combinatorialFourManifold T hT oT).signature := by
  obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem
    (S := J.boundary W) (m := 2) (z := oT.singularChain) hoT.2.1
  rw [hs.eq_of_compactSpace (Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2
    ⟨oT.singularChain, Q, hoT, hQ, rfl⟩)]
  have hempty : J.boundary W = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have : FiniteDimensional ℝ (relativeCohomology ℝ W ℝ (J.boundary W) 2) := by
    rw [hempty]
    exact finiteDimensional_relativeCohomology_empty_of_compactSpace J W 1
  let r : relativeCocycles ℝ W ℝ (J.boundary W) 2 →ₗ[ℝ]
      LinearMap.ker ((orderedComplex T).simplicialCoboundary ℝ 2) :=
    ((restriction 2).domRestrict _).codRestrict _ fun φ => by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, simplicialCoboundary_restriction,
        φ.2.2, map_zero]
  have hr : Function.Surjective r := by
    rintro ⟨a, ha⟩
    obtain ⟨φ, hφ, hφa⟩ := exists_restriction_eq 1 a ha
    refine ⟨⟨φ, ?_, hφ⟩, Subtype.ext hφa⟩
    rw [hempty]
    exact LinearMap.mem_ker.2 (singularCochainMap_restrict_empty ℝ 2 φ)
  have hcomp : Q.comp (Submodule.mkQ _) =
      ((orderedComplex T).cupForm fun ξ => oT.sign (simplexEquiv T 4 ξ)).comp r := by
    ext φ
    rw [QuadraticMap.comp_apply, Submodule.mkQ_apply, hQ,
      linearCombination_cochainCup_singularChain]
    rfl
  have h₁ := Submodule.mkQ_surjective
    ((relativeCoboundaries ℝ W ℝ (J.boundary W) 2).submoduleOf
      (relativeCocycles ℝ W ℝ (J.boundary W) 2))
  rw [QuadraticForm.sigPos_eq_of_comp_eq h₁ hr hcomp,
    QuadraticForm.sigNeg_eq_of_comp_eq h₁ hr hcomp]
  rfl

end Signature

end CraneYetter.Bridge
