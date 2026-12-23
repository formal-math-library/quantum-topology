import Canon.Lemmas.Checks.SimplicialTorsion.Proofs.Subdivision

/-!
# The torsion of the comparison of two triangulations of a closed 3-manifold

For any representation `ρ` of the fundamental group the torsion of the comparison of two
triangulations of a closed 3-manifold is `± det (ρ g)` for a class `g`. The triangulations have
linear subdivisions that a homeomorphism homotopic to the identity identifies, and each of the steps
between them changes the torsion by such a scalar.

## Main definitions

* `Checks.SimplicialTorsion.ambiguity`: the scalars `± det (ρ g)`.
* `Checks.SimplicialTorsion.comparison`: the torsion of a comparison.

## Main results

* `Checks.SimplicialTorsion.comparison_mem`
-/

noncomputable section

open Matrix Filter

namespace Checks.SimplicialTorsion

open SpineCalculus SpineCalculus.Torsion SpineCalculus.Singular
open SpineCalculus.Singular.LocalSystem

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type} [Field F] {r : ℕ}

section Ambiguity

variable (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)

/-- The determinants of the values of a representation and their negatives, the scalars up to
which a torsion is determined. -/
def ambiguity : Subgroup Fˣ :=
  ((Units.map (Int.castRingHom F : ℤ →* F)).coprod (Matrix.GeneralLinearGroup.det.comp ρ)).range

variable {ρ}

/-- The scalars of the ambiguity are the numbers `± det (ρ g)`. -/
theorem mem_ambiguity {u : Fˣ} : u ∈ ambiguity ρ ↔ ∃ g : FundamentalGroup X x₀,
    (u : F) = (ρ g : Matrix (Fin r) (Fin r) F).det ∨
      (u : F) = -(ρ g : Matrix (Fin r) (Fin r) F).det := by
  constructor
  · rintro ⟨⟨s, g⟩, rfl⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨g, Or.inl (by simp)⟩
    · exact ⟨g, Or.inr (by simp)⟩
  · rintro ⟨g, h | h⟩
    · exact ⟨(1, g), Units.ext (by simp [h])⟩
    · exact ⟨(-1, g), Units.ext (by simp [h])⟩

variable (ρ)

/-- Signs belong to the ambiguity. -/
theorem sign_mem (s : ℤˣ) : Units.map (Int.castRingHom F : ℤ →* F) s ∈ ambiguity ρ :=
  ⟨(s, 1), by rw [MonoidHom.coprod_apply, map_one, mul_one]⟩

/-- Determinants of the values belong to the ambiguity. -/
theorem detRange_le : detRange ρ ≤ ambiguity ρ := by
  rintro _ ⟨g, rfl⟩
  exact ⟨(1, g), by simp⟩

end Ambiguity

/-- The torsion of the comparison of two triangulations as a unit. -/
def comparison (ℒ : LocalSystem F (Fin r → F) X) (T T' : TriangulationB X) : Fˣ :=
  Units.mk0 (ℒ.coneTorsion T T') (ℒ.coneTorsion_ne_zero T T')

variable (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)

/-- Comparisons compose up to the ambiguity. -/
theorem comparison_trans_mem (T T' T'' : TriangulationB X) :
    comparison (ofRepresentation γ ρ) T T'' ∈ ambiguity ρ ↔
      comparison (ofRepresentation γ ρ) T' T'' * comparison (ofRepresentation γ ρ) T T' ∈
        ambiguity ρ := by
  obtain ⟨s, hs⟩ := exists_coneTorsion_trans F r T T' T''
  have e : comparison (ofRepresentation γ ρ) T T'' = Units.map (Int.castRingHom F : ℤ →* F) s *
      (comparison (ofRepresentation γ ρ) T' T'' * comparison (ofRepresentation γ ρ) T T') :=
    Units.ext (hs _)
  rw [e, Subgroup.mul_mem_cancel_left _ (sign_mem ρ s)]

/-- The comparison with a linear subdivision. -/
theorem comparison_subdivision_mem {T A : TriangulationB X} (h : IsLinearSubdivision T A) :
    comparison (ofRepresentation γ ρ) T A ∈ ambiguity ρ := by
  set ℒ := ofRepresentation γ ρ
  set ℒ₁ := ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) with hℒ₁
  obtain ⟨N, ⟨h1, h2⟩, h3, h4⟩ := (((ℒ.eventually_isFineFor T A).and
    (ℒ.eventually_isFineFor A A)).and ((ℒ₁.eventually_isFineFor T A).and
      (ℒ₁.eventually_isFineFor A A))).exists
  obtain ⟨u, hu, e⟩ := exists_matTorsion_coneMat_eq_mul_trivial γ ρ h
    (hasAcyclicRestrictions_comparisonMatrix γ h h3)
    (isSubdivisionMap_comparisonMatrix γ 1 h h3 h4) (isSubdivisionMap_comparisonMatrix γ ρ h h1 h2)
  obtain ⟨s, hs⟩ := exists_coneTorsion_trivial (F := F) (r := r) T A
  have hb : ∀ (ρ' : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)
      (U : TriangulationB X), (ofRepresentation γ ρ').boundaryMatrix U = U.twistedBoundary ρ' γ :=
    fun ρ' U => funext (boundaryMatrix_ofRepresentation U γ ρ')
  have e' : ℒ.coneTorsion T A = (u : F) * ((s : ℤ) : F) := by
    rw [← hs, ← ofRepresentation_one γ, ← hℒ₁, ← coneTorsion_eq _ T A h1, ← coneTorsion_eq _ T A h3,
      hb, hb, hb, hb]
    exact e
  have : comparison ℒ T A = u * Units.map (Int.castRingHom F : ℤ →* F) s := Units.ext e'
  rw [this]
  exact mul_mem (detRange_le ρ hu) (sign_mem ρ s)

/-- The comparison with the image under a map homotopic to the identity. -/
theorem comparison_ofHomeomorph_mem (T : TriangulationB X) (h : X ≃ₜ X)
    (hh : (h : C(X, X)).Homotopic (ContinuousMap.id X)) :
    comparison (ofRepresentation γ ρ) T (.ofHomeomorph T.complex (T.toHomeomorph.trans h)) ∈
      ambiguity ρ := by
  classical
  obtain ⟨H⟩ := hh.symm
  set ℒ := ofRepresentation γ ρ
  set T' : TriangulationB X := .ofHomeomorph T.complex (T.toHomeomorph.trans h)
  have hι : ∀ i, T.numVertices < i → IsEmpty (T.Simplex i × Fin r) :=
    fun i hi => isEmpty_simplex_prod T r hi.le
  obtain ⟨s, hs⟩ := exists_matTorsion_coneMat_one (F := F) hι
  obtain ⟨M, hM, hg⟩ :=
    ((ℒ.eventually_isFineFor T T').and (ℒ.eventually_isHomotopic_gauge T h H)).exists
  have hchain := hg.boundaryMatrix_mul_chainMatrix fun n =>
    ℒ.boundaryMatrix_mul_comparisonMatrix hM n
  -- the simplices of the two triangulations are the same, and the map moves their coefficients
  let g : ∀ k, (U : TriangulationB X) → U.Simplex k → ((Fin r → F) ≃ₗ[F] (Fin r → F)) :=
    fun k U s => ℒ.segment (convex_prismSet k) (LocalSystem.moveHomotopy H k s.toSingular)
      (level k 0 (SingularSubdivision.vertices k 0)) (level k 1 (SingularSubdivision.vertices k 0))
  let D : ∀ n, Matrix (T.Simplex n × Fin r) (T.Simplex n × Fin r) F := fun n =>
    chainMatrix (gauge T T (fun _ s => s) (fun k s => g k T s) n)
  have hdet : ∀ n, ∃ u ∈ detRange ρ, (D n).det = ((u : Fˣ) : F) := fun n => by
    choose u hu e using show ∀ s : T.Simplex n, ∃ u ∈ detRange ρ,
      LinearMap.det (g n T s).toLinearMap = ((u : Fˣ) : F) from
      fun s => ⟨_, ⟨_, rfl⟩, LinearMap.det_toLin' _⟩
    exact ⟨∏ s, u s, prod_mem fun s _ => hu s,
      (det_chainMatrix_gauge g T).trans (by simp only [e, Units.coe_prod])⟩
  choose d hd hD using hdet
  have hconj := matTorsion_coneMat_conj (M := ℒ.boundaryMatrix T') (M₂ := ℒ.boundaryMatrix T)
    (M' := ℒ.boundaryMatrix T) (M'₂ := ℒ.boundaryMatrix T) (f := D) (f₂ := fun _ => 1) (D := D)
    (D' := fun _ => 1) (fun n => by rw [hD]; exact Units.isUnit _)
    (fun n => by rw [det_one]; exact isUnit_one) (fun n => (hchain n).symm)
    (fun n => by rw [Matrix.one_mul, Matrix.mul_one]) (fun n => rfl) hι hι
  let w : Fˣ := ∏ i ∈ Finset.range (T.numVertices + 1), d i ^ ((-1 : ℤ) ^ i)
  have hw : w ∈ detRange ρ := prod_mem fun i _ => zpow_mem (hd i) _
  rw [show (∏ i ∈ Finset.range (T.numVertices + 1), (D i).det ^ ((-1 : ℤ) ^ i)) = (w : F) by
      simp only [w, hD, Units.coe_prod, Units.val_zpow_eq_zpow_val],
    hs _ (ℒ.boundaryMatrix_mul_boundaryMatrix T)] at hconj
  simp only [det_one, _root_.one_zpow, Finset.prod_const_one, mul_one] at hconj
  have e : Units.map (Int.castRingHom F : ℤ →* F) s = w * comparison ℒ T T' :=
    Units.ext (hconj.trans (congrArg _ (ℒ.coneTorsion_eq_of_isHomotopic T T' hM hg)))
  exact (Subgroup.mul_mem_cancel_left _ (detRange_le ρ hw)).1 (e ▸ sign_mem ρ s)

/-- **Closed 3-manifolds.** The torsion of the comparison of two triangulations belongs to the
ambiguity. -/
theorem comparison_mem [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (T T' : TriangulationB X) : comparison (ofRepresentation γ ρ) T T' ∈ ambiguity ρ := by
  obtain ⟨A, h, hh, hA, hB⟩ := exists_common_subdivision_homotopic T T'
  exact (Subgroup.mul_mem_cancel_left _ (comparison_subdivision_mem γ ρ hB)).1
    ((comparison_trans_mem γ ρ T T' _).1 ((comparison_trans_mem γ ρ T A _).2
      (mul_mem (comparison_ofHomeomorph_mem γ ρ A h hh) (comparison_subdivision_mem γ ρ hA))))

end Checks.SimplicialTorsion

end
