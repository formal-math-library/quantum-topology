/-
The torsion of the comparison of two triangulations of a 3-manifold with boundary.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.ClosedTorsion
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Embedding
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Flag

/-!
# Comparisons in a manifold with boundary

Let a compact space be a 3-manifold off a closed collared subset, over which a unimodular
representation fixes a flag with trivial quotients, and let two triangulations contain the subset
as a subcomplex.  After a subdivision the subcomplex is full, and the double is a closed
3-manifold: the square of the torsion of the comparison is the product of those of the double and
of the subcomplex, up to a sign that does not depend on the coefficients, and both are those of the
trivial coefficients.  So the torsion of the comparison is a sign.

## Main results

* `SpineCalculus.comap_incl_ofRepresentation`: the local system on a copy in the double.
* `SpineCalculus.exists_coneTorsion_eq_sign`: the torsion of the comparison is a sign.
-/

noncomputable section

open Matrix Filter

namespace SpineCalculus

open SpineCalculus.Torsion Singular Singular.LocalSystem

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type} [Field F] {r : ℕ} {B : Set X}
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)

/-- **The local system on a copy.**  On either copy in the double the pulled back representation
gives the local system of the representation. -/
theorem comap_incl_ofRepresentation (i : C(X, Double B)) (hi : ∀ x, Double.fold B (i x) = x)
    (γD : ∀ y, Path.Homotopic.Quotient (Double.incl₁ B x₀) y)
    (hγ : ∀ y, (γD y).map (Double.fold B) =
      (γ (Double.fold B y)).cast (Double.fold_incl₁ B x₀) rfl) :
    (ofRepresentation γD (ρ.comp (FundamentalGroup.mapOfEq (Double.fold B)
      (Double.fold_incl₁ B x₀)))).comap i = ofRepresentation γ ρ := by
  refine ext_val fun σ => ?_
  have e : FundamentalGroup.mapOfEq (Double.fold B) (Double.fold_incl₁ B x₀)
      (loopOf γD ((i.comp σ).comp edgePoint)) = loopOf γ (σ.comp edgePoint) :=
    mapOfEq_conj (Double.fold B) _ γ γD hγ ⟨(i.comp σ).comp edgePoint, rfl, rfl⟩ (hi _) (hi _)
      ⟨σ.comp edgePoint, rfl, rfl⟩ fun t => (hi _).symm
  show (Matrix.GeneralLinearGroup.toLin ((ρ.comp _) _)).toLinearEquiv = _
  rw [MonoidHom.comp_apply, e]
  rfl

variable {T T' : TriangulationB X} {D D' : TriangulationB (Double B)}
  {ι : Fin T.numVertices ↪o Fin D.numVertices} {ι' : Fin T'.numVertices ↪o Fin D'.numVertices}
  (hι : ∀ s ∈ T.faces, s.map ι.toEmbedding ∈ D.faces)
  (hι' : ∀ s ∈ T'.faces, s.map ι'.toEmbedding ∈ D'.faces) {i : C(X, Double B)}
  (hf : ∀ (y : ↥T.complex.stdRealization) (z : ↥D.complex.stdRealization),
    (z : Fin D.numVertices → ℝ) = TriangulationB.extendZero ι.toEmbedding y →
    D.toHomeomorph z = i (T.toHomeomorph y))
  (hf' : ∀ (y : ↥T'.complex.stdRealization) (z : ↥D'.complex.stdRealization),
    (z : Fin D'.numVertices → ℝ) = TriangulationB.extendZero ι'.toEmbedding y →
    D'.toHomeomorph z = i (T'.toHomeomorph y))
  {ℒ : LocalSystem F (Fin r → F) (Double B)} {N : ℕ} (hN : (ℒ.comap i).IsFineFor T T' N)

include hf hf' hN in
/-- The comparison on the double is the comparison on a copy. -/
theorem comparisonMatrix_copySimplex (k : ℕ) (p : D'.Simplex k × Fin r)
    (q : T.Simplex k × Fin r) :
    ℒ.comparisonMatrix D D' N k p (copySimplex T D ι hι q.1, q.2) =
      Finsupp.lmapDomain (Fin r → F) F (copySimplex T' D' ι' hι')
        ((ℒ.comap i).comparison T T' N k (Finsupp.single q.1 (Pi.single q.2 1))) p.1 p.2 := by
  rw [comparisonMatrix, chainMatrix_apply, ← ℒ.comparison_mapDomain (copySimplex T D ι hι)
    (fun s => toSingular_eq_comp (isRenumberingOver_of_toHomeomorph hι hf)
      (copySimplex_vertex T D ι hι s))
    (isRenumberingOver_of_toHomeomorph hι' hf') (copySimplex T' D' ι' hι') (fun s => rfl) hN,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

include hf hf' hN in
/-- Between two copies the comparison on the double is that of the space. -/
theorem comparisonMatrix_copySimplex_copySimplex (k : ℕ) (p : T'.Simplex k × Fin r)
    (q : T.Simplex k × Fin r) :
    ℒ.comparisonMatrix D D' N k (copySimplex T' D' ι' hι' p.1, p.2)
      (copySimplex T D ι hι q.1, q.2) = (ℒ.comap i).comparisonMatrix T T' N k p q := by
  rw [comparisonMatrix_copySimplex hι hι' hf hf' hN, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_apply (copySimplex_injective T' D' ι' hι' k),
    show q = (q.1, q.2) from rfl, comparisonMatrix, chainMatrix_apply]

include hf hf' hN in
/-- The comparison of a copy lies in the copy. -/
theorem comparisonMatrix_copySimplex_eq_zero (k : ℕ) (p : D'.Simplex k × Fin r)
    (q : T.Simplex k × Fin r)
    (hp : ∀ u : T'.Simplex k × Fin r, (copySimplex T' D' ι' hι' u.1, u.2) ≠ p) :
    ℒ.comparisonMatrix D D' N k p (copySimplex T D ι hι q.1, q.2) = 0 := by
  rw [comparisonMatrix_copySimplex hι hι' hf hf' hN, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨u, hu⟩ => hp (u, p.2) (Prod.ext hu rfl)]
  rfl

variable [T2Space X] [CompactSpace X] (hB : IsClosed B) (hne : B.Nonempty)
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥Bᶜ] (c : ↥B × ↥(Set.Ico (0 : ℝ) 1) → X)
  (hc : Topology.IsOpenEmbedding c) (hc0 : ∀ b, c (b, ⟨0, by simp⟩) = b)
  (hdet : ∀ g, (ρ g : Matrix (Fin r) (Fin r) F).det = 1) {g : X → Matrix (Fin r) (Fin r) F}
  (hg : ∀ x, (g x).det = 1) (hflag : IsFlagOn (ofRepresentation γ ρ) g B)

omit [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥Bᶜ] in
open Classical in
include hne hg hflag hdet in
/-- With doubles, the squares of the torsions of the comparison agree with those of the trivial
coefficients. -/
theorem sq_coneTorsion_eq_trivial_of_double [T2Space (Double B)] [CompactSpace (Double B)]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Double B)]
    (hT : ∀ x ∈ B, ∃ t ∈ T.faces, T.carrier t ⊆ B ∧ x ∈ T.carrier t)
    (hT' : ∀ x ∈ B, ∃ t ∈ T'.faces, T'.carrier t ⊆ B ∧ x ∈ T'.carrier t)
    {ι₁ ι₂ : Fin T.numVertices ↪o Fin D.numVertices}
    {ι₁' ι₂' : Fin T'.numVertices ↪o Fin D'.numVertices}
    (h : IsDoubleTriangulation T D ι₁ ι₂) (h' : IsDoubleTriangulation T' D' ι₁' ι₂')
    (hf₁ : ∀ (y : ↥T.complex.stdRealization) (z : ↥D.complex.stdRealization),
      (z : Fin D.numVertices → ℝ) = TriangulationB.extendZero ι₁.toEmbedding y →
      D.toHomeomorph z = Double.incl₁ B (T.toHomeomorph y))
    (hf₂ : ∀ (y : ↥T.complex.stdRealization) (z : ↥D.complex.stdRealization),
      (z : Fin D.numVertices → ℝ) = TriangulationB.extendZero ι₂.toEmbedding y →
      D.toHomeomorph z = Double.incl₂ B (T.toHomeomorph y))
    (hf₁' : ∀ (y : ↥T'.complex.stdRealization) (z : ↥D'.complex.stdRealization),
      (z : Fin D'.numVertices → ℝ) = TriangulationB.extendZero ι₁'.toEmbedding y →
      D'.toHomeomorph z = Double.incl₁ B (T'.toHomeomorph y))
    (hf₂' : ∀ (y : ↥T'.complex.stdRealization) (z : ↥D'.complex.stdRealization),
      (z : Fin D'.numVertices → ℝ) = TriangulationB.extendZero ι₂'.toEmbedding y →
      D'.toHomeomorph z = Double.incl₂ B (T'.toHomeomorph y)) :
    (ofRepresentation γ ρ).coneTorsion T T' ^ 2 =
      (ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).coneTorsion T T' ^ 2 := by
  obtain ⟨s, hs⟩ := exists_sq_matTorsion_coneMat_eq_of_double F r h h' hf₁ hf₂ hf₁' hf₂'
  obtain ⟨γD, hγD⟩ := exists_doubleLifts hne γ
  set φ := FundamentalGroup.mapOfEq (Double.fold B) (Double.fold_incl₁ B x₀) with hφ
  -- enough subdivisions
  have hev : ∀ᶠ N in atTop,
      ((ofRepresentation γ ρ).IsFineFor T T' N ∧ (ofRepresentation γ
          (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).IsFineFor T T' N) ∧
      ((LocalSystem.trivial X F (Fin 1 → F)).IsFineFor T T' N ∧
        (LocalSystem.trivial X F (Fin r → F)).IsFineFor T T' N) ∧
      (ofRepresentation γD (ρ.comp φ)).IsFineFor D D' N ∧
      (ofRepresentation γD
        ((1 : _ →* Matrix.GeneralLinearGroup (Fin r) F).comp φ)).IsFineFor D D' N :=
    ((LocalSystem.eventually_isFineFor _ T T').and (LocalSystem.eventually_isFineFor _ T T')).and
      (((LocalSystem.eventually_isFineFor _ T T').and
          (LocalSystem.eventually_isFineFor _ T T')).and
        ((LocalSystem.eventually_isFineFor _ D D').and (LocalSystem.eventually_isFineFor _ D D')))
  obtain ⟨N, ⟨hN, hN'⟩, ⟨hN₁, hNt⟩, hD, hD'⟩ := hev.exists
  -- the formula for a representation
  have key : ∀ (ρ' : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F),
      (ofRepresentation γ ρ').IsFineFor T T' N →
      (ofRepresentation γD (ρ'.comp φ)).IsFineFor D D' N →
      (ofRepresentation γ ρ').coneTorsion T T' ^ 2 =
        ((s : ℤ) : F) * ((ofRepresentation γD (ρ'.comp φ)).coneTorsion D D' *
          matTorsion (coneMat
            (restrictMat (InSet T' B r) (InSet T' B r) (d := fun n => n + 1)
              ((ofRepresentation γ ρ').boundaryMatrix T'))
            (restrictMat (InSet T B r) (InSet T B r) (d := fun n => n + 1)
              ((ofRepresentation γ ρ').boundaryMatrix T))
            (restrictMat (InSet T' B r) (InSet T B r) (d := id)
              fun k => (ofRepresentation γ ρ').comparisonMatrix T T' N k))) := by
    intro ρ' hρ hρD
    have hne₀ := matTorsion_restrict_comparison_ne_zero (ofRepresentation γ ρ') hρ hT hT'
      (InSet T' B r) (InSet T B r) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
    have hneX := coneTorsion_ne_zero (ofRepresentation γ ρ') T T'
    have eX : ∀ U : TriangulationB X,
        (ofRepresentation γ ρ').boundaryMatrix U = U.twistedBoundary ρ' γ :=
      fun U => funext (boundaryMatrix_ofRepresentation U γ ρ')
    have eD : ∀ U : TriangulationB (Double B),
        (ofRepresentation γD (ρ'.comp φ)).boundaryMatrix U = U.twistedBoundary (ρ'.comp φ) γD :=
      fun U => funext (boundaryMatrix_ofRepresentation U γD (ρ'.comp φ))
    have e₁ := comap_incl_ofRepresentation γ ρ' (Double.incl₁ B) (Double.fold_incl₁ B) γD hγD
    have e₂ := comap_incl_ofRepresentation γ ρ' (Double.incl₂ B) (Double.fold_incl₂ B) γD hγD
    rw [← coneTorsion_eq _ T T' hρ, eX, eX] at hneX
    rw [eX, eX] at hne₀
    rw [← coneTorsion_eq _ T T' hρ, ← coneTorsion_eq _ D D' hρD, eX, eX, eD, eD]
    refine hs ρ' γ γ γD γD hγD hγD _ _ (fun k => ?_) (fun k => ?_)
      (fun k p q hp hq => comparisonMatrix_eq_zero_of_subset _ hρ hT' hq hp) (fun k p q => ?_)
      (fun k z q hz => ?_) (fun k p q => ?_) (fun k z q hz => ?_) hne₀ hneX
    · rw [← congrFun (eX T') k, ← congrFun (eX T) k]
      exact boundaryMatrix_mul_comparisonMatrix _ hρ k
    · rw [← congrFun (eD D') k, ← congrFun (eD D) k]
      exact boundaryMatrix_mul_comparisonMatrix _ hρD k
    · rw [← e₁]
      exact comparisonMatrix_copySimplex_copySimplex h.map_mem₁ h'.map_mem₁ hf₁ hf₁'
        (e₁.symm ▸ hρ) k p q
    · exact comparisonMatrix_copySimplex_eq_zero h.map_mem₁ h'.map_mem₁ hf₁ hf₁'
        (e₁.symm ▸ hρ) k z q hz
    · rw [← e₂]
      exact comparisonMatrix_copySimplex_copySimplex h.map_mem₂ h'.map_mem₂ hf₂ hf₂'
        (e₂.symm ▸ hρ) k p q
    · exact comparisonMatrix_copySimplex_eq_zero h.map_mem₂ h'.map_mem₂ hf₂ hf₂'
        (e₂.symm ▸ hρ) k z q hz
  rw [key ρ hN hD, key 1 hN' hD', MonoidHom.one_comp,
    coneTorsion_eq_trivial_of_closed γD (ρ.comp φ) D D' fun a => hdet _, ofRepresentation_one γ,
    matTorsion_inSet_eq_trivial_of_flag hg hflag hT hT' hN hNt hN₁]

include hB hne hc hc0 hdet hg hflag in
/-- **Manifolds with boundary.**  The torsion of the comparison of two triangulations that contain
the boundary as a subcomplex is a sign. -/
theorem exists_coneTorsion_eq_sign
    (hT : ∀ x ∈ B, ∃ t ∈ T.faces, T.carrier t ⊆ B ∧ x ∈ T.carrier t)
    (hT' : ∀ x ∈ B, ∃ t ∈ T'.faces, T'.carrier t ⊆ B ∧ x ∈ T'.carrier t) :
    ∃ s : ℤˣ, (ofRepresentation γ ρ).coneTorsion T T' = ((s : ℤ) : F) := by
  obtain ⟨T₁, hsub, hT₁⟩ := exists_subdivision_full T
  obtain ⟨T₁', hsub', hT₁'⟩ := exists_subdivision_full T'
  obtain ⟨hfull, hU⟩ := hT₁ B hT
  obtain ⟨hfull', hU'⟩ := hT₁' B hT'
  obtain ⟨D, ι₁, ι₂, hι, -, hfaces, hf₁, hf₂⟩ := Double.exists_triangulation T₁ hB hU hfull
  obtain ⟨D', ι₁', ι₂', hι', -, hfaces', hf₁', hf₂'⟩ :=
    Double.exists_triangulation T₁' hB hU' hfull'
  have := Double.t2Space hB
  have := Double.compactSpace B
  have := (Double.nonempty_chartedSpace hB c hc hc0).some
  have hsq := sq_coneTorsion_eq_trivial_of_double γ ρ hne hdet hg hflag hU hU'
    ⟨hι, hfaces, hfull⟩ ⟨hι', hfaces', hfull'⟩ hf₁ hf₂ hf₁' hf₂'
  obtain ⟨t, ht⟩ : ∃ t : ℤˣ, (ofRepresentation γ ρ).coneTorsion T₁ T₁' = ((t : ℤ) : F) *
      (ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).coneTorsion T₁ T₁' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  obtain ⟨s₁, hs₁⟩ := exists_coneTorsion_trans F r T T₁ T₁'
  obtain ⟨s₂, hs₂⟩ := exists_coneTorsion_trans F r T T' T₁'
  obtain ⟨u, hu⟩ := exists_coneTorsion_trivial (F := F) (r := r) T T'
  set ℒ := ofRepresentation γ ρ
  set ℒ₁ := ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) with hℒ₁
  -- both systems have `s₁ τ(T₁, T₁') τ(T, T₁) = s₂ τ(T', T₁') τ(T, T')`
  have h1 := (hs₁ ℒ).symm.trans (hs₂ ℒ)
  have h0 := (hs₁ ℒ₁).symm.trans (hs₂ ℒ₁)
  rw [coneTorsion_eq_trivial_of_subdivision γ ρ hsub hdet,
    coneTorsion_eq_trivial_of_subdivision γ ρ hsub' hdet, ht, ← hℒ₁] at h1
  refine ⟨t * u, mul_left_cancel₀ (mul_ne_zero (intUnit_cast_ne_zero s₂)
    (coneTorsion_ne_zero ℒ₁ T' T₁')) ?_⟩
  rw [intUnit_cast_mul, ← hu, ← ofRepresentation_one γ, ← hℒ₁]
  linear_combination -h1 + ((t : ℤ) : F) * h0

end SpineCalculus

end
