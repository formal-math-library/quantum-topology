import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.ConeTorsion
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Relation
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Changes of coefficients

Maps of coefficients that commute with the transports commute with boundaries and comparisons.
Changing the paths to the points conjugates the local system of a representation by such maps,
given by block diagonal matrices; and the torsion of a comparison for the trivial system, being
the image of an integral one, is a sign.

## Main definitions

* `SpineCalculus.Singular.LocalSystem.conj`, `SpineCalculus.Singular.LocalSystem.trivial`

## Main results

* `SpineCalculus.Singular.LocalSystem.comparison_coeffMap`
* `SpineCalculus.Singular.LocalSystem.ofRepresentation_eq_conj`
* `SpineCalculus.Singular.exists_coneTorsion_trivial`
-/

noncomputable section

namespace SpineCalculus.Singular

open SingularSubdivision Matrix

variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V]
  [Module R V] {R' : Type*} [CommRing R'] {V' : Type*} [AddCommGroup V'] [Module R' V'] {k : ℕ}

/-- The pairs of a vector and its image. -/
def graphRel (φ : V →+ V') : AddSubgroup (V × V') :=
  (φ.comp (AddMonoidHom.fst V V') - AddMonoidHom.snd V V').ker

/-- A pair is in the graph when the second vector is the image of the first. -/
theorem mem_graphRel {φ : V →+ V'} {p : V × V'} : p ∈ graphRel φ ↔ φ p.1 = p.2 := by
  simp [graphRel, sub_eq_zero]

/-- Coefficients of simplices mapped at their least vertices. -/
def coeffMap (φ : X → V →+ V') (T : TriangulationB X) (k : ℕ) :
    (T.Simplex k →₀ V) →+ (T.Simplex k →₀ V') :=
  Finsupp.liftAddHom fun s => (Finsupp.singleAddHom s).comp (φ (s.toSingular (vertices k 0)))

/-- The mapped coefficient of a simplex. -/
theorem coeffMap_apply (φ : X → V →+ V') (T : TriangulationB X) (c : T.Simplex k →₀ V)
    (s : T.Simplex k) : coeffMap φ T k c s = φ (s.toSingular (vertices k 0)) (c s) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single t u =>
    rw [show coeffMap φ T k (Finsupp.single t u) =
      Finsupp.single t (φ (t.toSingular (vertices k 0)) u) by simp [coeffMap]]
    by_cases h : t = s
    · subst h
      simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

/-- A related pair over graphs is a chain and its image. -/
theorem mem_relatedSimplices_graph {φ : X → V →+ V'} {T : TriangulationB X}
    {z : (T.Simplex k →₀ V) × (T.Simplex k →₀ V')} :
    z ∈ relatedSimplices T (fun x => graphRel (φ x)) Set.univ k ↔ coeffMap φ T k z.1 = z.2 := by
  refine ⟨fun h => Finsupp.ext fun s => ?_,
    fun h s => ⟨?_, fun hs => absurd (Set.subset_univ _) hs⟩⟩
  · rw [coeffMap_apply]
    exact mem_graphRel.1 (h s).1
  · rw [← h, coeffMap_apply]
    exact mem_graphRel.2 rfl

namespace LocalSystem

/-- Local systems with the same transports are equal. -/
theorem ext_val {ℒ ℒ' : LocalSystem R V X} (h : ∀ σ, ℒ.val σ = ℒ'.val σ) : ℒ = ℒ' := by
  cases ℒ
  cases ℒ'
  congr
  exact funext h

section Natural

variable (ℒ : LocalSystem R V X) (ℒ' : LocalSystem R' V' X) {φ : X → V →+ V'}
  (hφ : ∀ (σ : C(Splx 1, X)) u,
    φ (σ (vertices 1 1)) (ℒ.val σ u) = ℒ'.val σ (φ (σ (vertices 1 0)) u))
include hφ

/-- A map of coefficients gives related local systems. -/
theorem isRelatedOn_graphRel : ℒ.IsRelatedOn ℒ' (fun x => graphRel (φ x)) Set.univ :=
  fun σ _ _ hp => mem_graphRel.2 ((hφ σ _).trans (congrArg _ (mem_graphRel.1 hp)))

/-- Maps of coefficients commute with boundaries. -/
theorem simplexBdry_coeffMap (T : TriangulationB X) (c : T.Simplex (k + 1) →₀ V) :
    coeffMap φ T k (ℒ.simplexBdry T k c) = ℒ'.simplexBdry T k (coeffMap φ T (k + 1) c) :=
  mem_relatedSimplices_graph.1 ((isRelatedOn_graphRel ℒ ℒ' hφ).simplexBdry_mem
    (z := (c, coeffMap φ T (k + 1) c)) (mem_relatedSimplices_graph.2 rfl))

/-- Maps of coefficients commute with comparisons. -/
theorem comparison_coeffMap {T T' : TriangulationB X} {N : ℕ} (h : ℒ.IsFineFor T T' N)
    (h' : ℒ'.IsFineFor T T' N) (c : T.Simplex k →₀ V) :
    coeffMap φ T' k (ℒ.comparison T T' N k c) =
      ℒ'.comparison T T' N k (coeffMap φ T k c) :=
  mem_relatedSimplices_graph.1 ((isRelatedOn_graphRel ℒ ℒ' hφ).comparison_mem
    (exists_carrier_subset_univ T') h h' (z := (c, coeffMap φ T k c))
    (mem_relatedSimplices_graph.2 rfl))

end Natural

variable (ℒ : LocalSystem R V X)

/-- The local system conjugated by automorphisms at the points. -/
def conj (g : X → (V ≃ₗ[R] V)) : LocalSystem R V X where
  val σ := (g (σ (vertices 1 0))).symm.trans ((ℒ.val σ).trans (g (σ (vertices 1 1))))
  val_triangle σ := by
    have hv : ∀ i j, σ.comp (face 1 i) (vertices 1 j) = σ (vertices 2 (i.succAbove j)) :=
      fun i j => congrArg σ (by rw [face_eq_affine]; exact affine_vertex _ j)
    ext u
    simp only [hv, ℒ.val_triangle σ, LinearEquiv.trans_apply]
    rw [show (0 : Fin 3).succAbove 0 = 1 from rfl, show (0 : Fin 3).succAbove 1 = 2 from rfl,
      show (1 : Fin 3).succAbove 0 = 0 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl,
      show (2 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl,
      LinearEquiv.symm_apply_apply]

/-- The automorphisms intertwine a local system with its conjugate. -/
theorem conj_intertwine (g : X → (V ≃ₗ[R] V)) (σ : C(Splx 1, X)) (u : V) :
    (g (σ (vertices 1 1))).toLinearMap.toAddMonoidHom (ℒ.val σ u) =
      (ℒ.conj g).val σ ((g (σ (vertices 1 0))).toLinearMap.toAddMonoidHom u) := by
  simp [conj]

variable (R V X) in
/-- The local system with trivial transports. -/
def trivial : LocalSystem R V X where
  val _ := LinearEquiv.refl R V
  val_triangle _ := rfl

end LocalSystem

section Gauge

variable {F : Type} [Field F] {r : ℕ}

/-- The change of coefficients by automorphisms is a gauge map. -/
theorem coeffMap_eq_gauge (g : X → ((Fin r → F) ≃ₗ[F] (Fin r → F))) (T : TriangulationB X)
    (c : T.Simplex k →₀ (Fin r → F)) :
    coeffMap (fun x => (g x).toLinearMap.toAddMonoidHom) T k c =
      gauge T T (fun _ s => s) (fun k s => g (s.toSingular (vertices k 0))) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s u =>
    rw [gauge_single]
    simp [coeffMap]

/-- The determinant of a gauge map is the product of the determinants. -/
theorem det_chainMatrix_gauge (g : ∀ k, (T : TriangulationB X) → T.Simplex k →
    ((Fin r → F) ≃ₗ[F] (Fin r → F))) (T : TriangulationB X) :
    (chainMatrix (gauge T T (fun _ s => s) (fun k s => g k T s) k)).det =
      ∏ s : T.Simplex k, LinearMap.det (g k T s).toLinearMap := by
  classical
  have h : chainMatrix (gauge T T (fun _ s => s) (fun k s => g k T s) k) =
      (blockDiagonal fun s : T.Simplex k => LinearMap.toMatrix' (g k T s).toLinearMap).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [chainMatrix_gauge, Matrix.submatrix_apply, Equiv.prodComm_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Prod.swap_prod_mk, blockDiagonal_apply]
    by_cases h : a = c
    · subst h
      simp [LinearMap.toMatrix'_apply]
    · simp [h, Ne.symm h]
  rw [h, Matrix.det_submatrix_equiv_self, det_blockDiagonal]
  simp only [LinearMap.det_toMatrix']

namespace LocalSystem

/-- The local system of a representation for other paths to the points is a conjugate. -/
theorem ofRepresentation_eq_conj {x₀ : X} (γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F) :
    ofRepresentation γ' ρ = (ofRepresentation γ ρ).conj fun x =>
      (Matrix.GeneralLinearGroup.toLin
        (ρ (FundamentalGroup.fromPath ((γ x).trans (γ' x).symm)))).toLinearEquiv := by
  refine ext_val fun σ => LinearEquiv.ext fun u => ?_
  let e : X → FundamentalGroup X x₀ := fun x =>
    FundamentalGroup.fromPath ((γ x).trans (γ' x).symm)
  have h0 : (σ.comp edgePoint) 0 = σ (vertices 1 0) := congrArg σ edgePoint_zero
  have h1 : (σ.comp edgePoint) 1 = σ (vertices 1 1) := congrArg σ edgePoint_one
  let p : Path (σ (vertices 1 0)) (σ (vertices 1 1)) := ⟨σ.comp edgePoint, h0, h1⟩
  have hl : loopOf γ' (σ.comp edgePoint) * e (σ (vertices 1 0)) =
      e (σ (vertices 1 1)) * loopOf γ (σ.comp edgePoint) := by
    rw [loopOf_eq γ' _ p fun _ => rfl, loopOf_eq γ _ p fun _ => rfl, FundamentalGroup.mul_def,
      FundamentalGroup.mul_def]
    simp only [e, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
      Path.Homotopic.Quotient.trans_assoc]
    congr 1
    rw [← Path.Homotopic.Quotient.trans_assoc (γ' (σ (vertices 1 0))).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (γ (σ (vertices 1 1))).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have hm : ∀ v, (ρ (loopOf γ' (σ.comp edgePoint)) : Matrix (Fin r) (Fin r) F) *ᵥ
      ((ρ (e (σ (vertices 1 0))) : Matrix (Fin r) (Fin r) F) *ᵥ v) =
      (ρ (e (σ (vertices 1 1))) : Matrix (Fin r) (Fin r) F) *ᵥ
        ((ρ (loopOf γ (σ.comp edgePoint)) : Matrix (Fin r) (Fin r) F) *ᵥ v) := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, ← map_mul,
      ← map_mul, hl]
  let E : X → ((Fin r → F) ≃ₗ[F] (Fin r → F)) := fun x =>
    (Matrix.GeneralLinearGroup.toLin (ρ (e x))).toLinearEquiv
  refine Eq.trans ?_ (hm ((E (σ (vertices 1 0))).symm u))
  exact congrArg (fun w => (ρ (loopOf γ' (σ.comp edgePoint)) : Matrix (Fin r) (Fin r) F) *ᵥ w)
    ((E (σ (vertices 1 0))).apply_symm_apply u).symm

/-- The trivial representation has the trivial local system. -/
theorem ofRepresentation_one {x₀ : X} (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ofRepresentation γ (1 : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F) =
      LocalSystem.trivial X F (Fin r → F) := by
  refine ext_val fun σ => LinearEquiv.ext fun u => ?_
  exact Matrix.one_mulVec u

end LocalSystem

/-- **The trivial system.** The torsion of a comparison with trivial coefficients is a sign. -/
theorem exists_coneTorsion_trivial (T T' : TriangulationB X) :
    ∃ s : ℤˣ, (LocalSystem.trivial X F (Fin r → F)).coneTorsion T T' = ((s : ℤ) : F) := by
  classical
  let ℒ := LocalSystem.trivial X ℤ (Fin r → ℤ)
  let φ : X → (Fin r → ℤ) →+ (Fin r → F) := fun _ => (Int.castAddHom F).compLeft (Fin r)
  have hφ : ∀ (σ : C(Splx 1, X)) u, φ (σ (vertices 1 1)) (ℒ.val σ u) =
      (LocalSystem.trivial X F (Fin r → F)).val σ (φ (σ (vertices 1 0)) u) := fun _ _ => rfl
  obtain ⟨N, hN, hN'⟩ := ((ℒ.eventually_isFineFor T T').and
    ((LocalSystem.trivial X F (Fin r → F)).eventually_isFineFor T T')).exists
  have hsingle : ∀ {T : TriangulationB X} {k} (q : T.Simplex k) (j : Fin r),
      coeffMap φ T k (Finsupp.single q (Pi.single j 1)) =
        Finsupp.single q (Pi.single j (1 : F)) := fun {T k} q j => by
    simp only [coeffMap, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply,
      Finsupp.singleAddHom_apply]
    congr 1
    funext i
    simp [φ, Pi.single_apply]
  have hM : ∀ (T : TriangulationB X) n, (LocalSystem.trivial X F (Fin r → F)).boundaryMatrix T n =
      (ℒ.boundaryMatrix T n).map ((↑) : ℤ → F) := fun T n => Matrix.ext fun p ⟨q, j⟩ => by
    rw [Matrix.map_apply, LocalSystem.boundaryMatrix, LocalSystem.boundaryMatrix,
      chainMatrix_apply, chainMatrix_apply, ← hsingle,
      ← LocalSystem.simplexBdry_coeffMap ℒ _ hφ, coeffMap_apply]
    rfl
  have hf : ∀ n, (LocalSystem.trivial X F (Fin r → F)).comparisonMatrix T T' N n =
      (ℒ.comparisonMatrix T T' N n).map ((↑) : ℤ → F) := fun n => Matrix.ext fun p ⟨q, j⟩ => by
    rw [Matrix.map_apply, LocalSystem.comparisonMatrix, LocalSystem.comparisonMatrix,
      chainMatrix_apply, chainMatrix_apply, ← hsingle,
      ← LocalSystem.comparison_coeffMap ℒ _ hφ hN hN', coeffMap_apply]
    rfl
  obtain ⟨hs0, hs⟩ := ℒ.comparisonMatrix_surjective hN
  obtain ⟨hi0, hi⟩ := ℒ.comparisonMatrix_injective hN
  obtain ⟨s, h⟩ := SpineCalculus.Torsion.exists_matTorsion_coneMat_intCast (F := F)
    (ℒ.boundaryMatrix_mul_boundaryMatrix T') (ℒ.boundaryMatrix_mul_boundaryMatrix T)
    (ℒ.boundaryMatrix_mul_comparisonMatrix hN) hs0 hi0 hs hi
    (m := T.numVertices + T'.numVertices) (fun i hi => isEmpty_simplex_prod T' r (by omega))
    (fun i hi => isEmpty_simplex_prod T r (by omega))
  refine ⟨s, ?_⟩
  rw [← LocalSystem.coneTorsion_eq _ T T' hN', ← h]
  simp only [← hM, ← hf]

end Gauge

end SpineCalculus.Singular
