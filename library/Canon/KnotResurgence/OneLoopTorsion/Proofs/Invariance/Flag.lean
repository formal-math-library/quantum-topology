/-
The comparison on a subcomplex over which the transports fix a flag.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Coefficients
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.DoubleTorsion
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.FlagTorsion
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Restrict

/-!
# Subcomplexes with a fixed flag

Let bases of determinant one at the points of a set make the transports along the paths in it
upper unitriangular.  Then the boundaries and the comparison of two triangulations, restricted to
the simplices in the set, are triangular with the trivial coefficients on the diagonal, and the
torsion of the restricted cone is that of the trivial coefficients.

## Main definitions

* `SpineCalculus.flagRel`: vectors that end at a given step of the flag, with their coordinate.

## Main results

* `SpineCalculus.matTorsion_inSet_eq_trivial_of_flag`
-/

noncomputable section

open Matrix

namespace SpineCalculus

open SpineCalculus.Torsion Singular Singular.LocalSystem SingularSubdivision

variable {X : Type*} [TopologicalSpace X] {F : Type} [Field F] {r : ℕ}

/-- The pairs of a vector whose coordinates in the basis `g x` vanish after the `l`-th and of that
coordinate. -/
def flagRel (g : X → Matrix (Fin r) (Fin r) F) (l : Fin r) (x : X) :
    AddSubgroup ((Fin r → F) × (Fin 1 → F)) where
  carrier := {p | (∀ i, l < i → ((g x)⁻¹ *ᵥ p.1) i = 0) ∧ ((g x)⁻¹ *ᵥ p.1) l = p.2 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq :=
    ⟨fun i hi => by simp [Matrix.mulVec_add, hp.1 i hi, hq.1 i hi],
      by simp [Matrix.mulVec_add, hp.2, hq.2]⟩
  neg_mem' {p} hp :=
    ⟨fun i hi => by simp [Matrix.mulVec_neg, hp.1 i hi], by simp [Matrix.mulVec_neg, hp.2]⟩

/-- The transports of `ℒ` along the paths in `A` are upper unitriangular in the bases `g`. -/
def IsFlagOn (ℒ : LocalSystem F (Fin r → F) X) (g : X → Matrix (Fin r) (Fin r) F) (A : Set X) :
    Prop :=
  ∀ σ : C(Splx 1, X), Set.range σ ⊆ A → ∀ i j, j ≤ i →
    ((g (σ (vertices 1 1)))⁻¹ * LinearMap.toMatrix' (ℒ.val σ).toLinearMap *
      g (σ (vertices 1 0))) i j = if i = j then 1 else 0

variable {g : X → Matrix (Fin r) (Fin r) F} (hg : ∀ x, (g x).det = 1) {A : Set X}

include hg in
/-- A flag relates the system with the trivial one. -/
theorem isRelatedOn_flagRel {ℒ : LocalSystem F (Fin r → F) X} (hℒ : IsFlagOn ℒ g A) (l : Fin r) :
    ℒ.IsRelatedOn (LocalSystem.trivial X F (Fin 1 → F)) (flagRel g l) A := by
  intro σ hσ p hp
  have e : (g (σ (vertices 1 1)))⁻¹ *ᵥ ℒ.val σ p.1 =
      ((g (σ (vertices 1 1)))⁻¹ * LinearMap.toMatrix' (ℒ.val σ).toLinearMap *
        g (σ (vertices 1 0))) *ᵥ ((g (σ (vertices 1 0)))⁻¹ *ᵥ p.1) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      (by rw [hg]; exact isUnit_one), Matrix.mul_one, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec]
    rfl
  have hterm : ∀ i, l ≤ i → ((g (σ (vertices 1 1)))⁻¹ *ᵥ ℒ.val σ p.1) i =
      if i = l then ((g (σ (vertices 1 0)))⁻¹ *ᵥ p.1) l else 0 := fun i hi => by
    rw [e, Matrix.mulVec, dotProduct, Finset.sum_eq_single l]
    · rw [hℒ σ hσ i l hi]
      split_ifs <;> simp
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [hℒ σ hσ i j (h.le.trans hi), if_neg (h.trans_le hi).ne', zero_mul]
      · rw [hp.1 j h, mul_zero]
    · exact fun h => absurd (Finset.mem_univ l) h
  refine ⟨fun i hi => (hterm i hi.le).trans (if_neg hi.ne'), ?_⟩
  show ((g (σ (vertices 1 1)))⁻¹ *ᵥ ℒ.val σ p.1) l = p.2 0
  rw [hterm l le_rfl, if_pos rfl, hp.2]

variable {T T' : TriangulationB X}

/-- The simplices of a triangulation in a set. -/
abbrev SimplexIn (T : TriangulationB X) (A : Set X) (n : ℕ) : Type :=
  {s : T.Simplex n // T.carrier s.1 ⊆ A}

include hg in
/-- A map of chains that respects the flag relations has triangular blocks on the simplices in
the set. -/
theorem isFlagBlock_of_related {k n : ℕ} [Fintype (SimplexIn T A k)]
    [Fintype (SimplexIn T' A n)]
    (f : (T.Simplex k →₀ (Fin r → F)) →ₗ[F] (T'.Simplex n →₀ (Fin r → F)))
    (f₁ : (T.Simplex k →₀ (Fin 1 → F)) →ₗ[F] (T'.Simplex n →₀ (Fin 1 → F)))
    (hf : ∀ l, ∀ z ∈ relatedSimplices T (flagRel g l) A k,
      (f z.1, f₁ z.2) ∈ relatedSimplices T' (flagRel g l) A n) :
    IsFlagBlock (fun s : SimplexIn T' A n => g (s.1.toSingular (vertices n 0)))
      (fun s : SimplexIn T A k => g (s.1.toSingular (vertices k 0)))
      ((chainMatrix f).submatrix (Prod.map Subtype.val id) (Prod.map Subtype.val id))
      ((chainMatrix f₁).submatrix (fun s => (s.1, 0)) fun s => (s.1, 0)) := by
  classical
  intro a b i j hji
  set u : Fin r → F := g (b.1.toSingular (vertices k 0)) *ᵥ Pi.single j 1 with hu
  have hmem : (Finsupp.single b.1 u, Finsupp.single b.1 (Pi.single 0 1)) ∈
      relatedSimplices T (flagRel g j) A k := by
    refine single_mem_relatedSimplices (p := (u, Pi.single 0 1)) b.2 ?_
    have e : (g (b.1.toSingular (vertices k 0)))⁻¹ *ᵥ u = Pi.single j 1 := by
      rw [hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [hg]; exact isUnit_one),
        Matrix.one_mulVec]
    exact ⟨fun l hl => by rw [e, Pi.single_eq_of_ne hl.ne'], by simp [e]⟩
  obtain ⟨h1, h2⟩ := (hf j _ hmem a.1).1
  have hblock : blockAt ((chainMatrix f).submatrix (Prod.map Subtype.val id)
      (Prod.map Subtype.val id)) a b *ᵥ u = f (Finsupp.single b.1 u) a.1 := by
    funext l
    have h := congrFun (chainMatrix_mulVec f (Finsupp.single b.1 u)) (a.1, l)
    rw [coordEquiv_apply] at h
    rw [← h]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, coordEquiv_apply]
    rw [Finset.sum_eq_single b.1 (fun c _ hc => by simp [Finsupp.single_eq_of_ne hc])
      fun h => absurd (Finset.mem_univ _) h]
    simp [blockAt]
  have hcol : ((g (a.1.toSingular (vertices n 0)))⁻¹ *
      blockAt ((chainMatrix f).submatrix (Prod.map Subtype.val id) (Prod.map Subtype.val id)) a b *
      g (b.1.toSingular (vertices k 0))) i j =
      ((g (a.1.toSingular (vertices n 0)))⁻¹ *ᵥ f (Finsupp.single b.1 u) a.1) i := by
    rw [← hblock, hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mul_assoc]
    rfl
  rw [hcol]
  rcases hji.eq_or_lt with rfl | hlt
  · rw [if_pos rfl, h2, Matrix.submatrix_apply, chainMatrix_apply]
  · rw [if_neg hlt.ne', h1 i hlt]

open Classical in
/-- The cone on the simplices in a flagged set in the trivial coefficients of rank one. -/
theorem exists_matTorsion_inSet_eq_pow (T T' : TriangulationB X) (A : Set X)
    (hT : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t)
    (hT' : ∀ x ∈ A, ∃ t ∈ T'.faces, T'.carrier t ⊆ A ∧ x ∈ T'.carrier t) :
    ∃ s : ℤˣ, ∀ (ℒ : LocalSystem F (Fin r → F) X) (g' : X → Matrix (Fin r) (Fin r) F),
      (∀ x, (g' x).det = 1) → IsFlagOn ℒ g' A → ∀ N, ℒ.IsFineFor T T' N →
      (LocalSystem.trivial X F (Fin 1 → F)).IsFineFor T T' N →
      matTorsion (coneMat
          (restrictMat (InSet T' A r) (InSet T' A r) (d := fun n => n + 1) (ℒ.boundaryMatrix T'))
          (restrictMat (InSet T A r) (InSet T A r) (d := fun n => n + 1) (ℒ.boundaryMatrix T))
          (restrictMat (InSet T' A r) (InSet T A r) (d := id)
            fun k => ℒ.comparisonMatrix T T' N k)) =
        ((s : ℤ) : F) * matTorsion (coneMat
          (restrictMat (InSet T' A 1) (InSet T' A 1) (d := fun n => n + 1)
            ((LocalSystem.trivial X F (Fin 1 → F)).boundaryMatrix T'))
          (restrictMat (InSet T A 1) (InSet T A 1) (d := fun n => n + 1)
            ((LocalSystem.trivial X F (Fin 1 → F)).boundaryMatrix T))
          (restrictMat (InSet T' A 1) (InSet T A 1) (d := id) fun k =>
            (LocalSystem.trivial X F (Fin 1 → F)).comparisonMatrix T T' N k)) ^ r := by
  have hb : ∀ (U : TriangulationB X), U.numVertices ≤ T.numVertices + T'.numVertices →
      ∀ i, T.numVertices + T'.numVertices < i → IsEmpty (SimplexIn U A i) := fun U hU i hi =>
    ⟨fun a => absurd (LocalSystem.lt_numVertices a.1) (by omega)⟩
  let e : ∀ (U : TriangulationB X) n, SimplexIn U A n × Fin r ≃ {p // InSet U A r n p} :=
    fun U n =>
    { toFun := fun a => ⟨(a.1.1, a.2), a.1.2⟩
      invFun := fun a => (⟨a.1.1, a.2⟩, a.1.2)
      left_inv := fun a => rfl
      right_inv := fun a => rfl }
  let e₁ : ∀ (U : TriangulationB X) n, SimplexIn U A n ≃ {p // InSet U A 1 n p} := fun U n =>
    { toFun := fun a => ⟨(a.1, 0), a.2⟩
      invFun := fun a => ⟨a.1.1, a.2⟩
      left_inv := fun a => rfl
      right_inv := fun a => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)) }
  have hle : T.numVertices ≤ T.numVertices + T'.numVertices := Nat.le_add_right _ _
  have hle' : T'.numVertices ≤ T.numVertices + T'.numVertices := Nat.le_add_left _ _
  have hempty : ∀ (U : TriangulationB X) (k : ℕ), U.numVertices ≤ T.numVertices + T'.numVertices →
      ∀ i, T.numVertices + T'.numVertices < i → IsEmpty {p // InSet U A k i p} := fun U k hU i hi =>
    ⟨fun p => absurd (LocalSystem.lt_numVertices p.1.1) (by omega)⟩
  obtain ⟨s₁, hs₁⟩ := exists_matTorsion_coneMat_submatrix (F := F) (fun n => e T' n)
    (fun n => e T n) (hempty T' r hle') (hempty T r hle)
  obtain ⟨s₂, hs₂⟩ := exists_matTorsion_coneMat_submatrix (F := F) (fun n => e₁ T' n)
    (fun n => e₁ T n) (hempty T' 1 hle') (hempty T 1 hle)
  obtain ⟨s₃, hs₃⟩ := exists_matTorsion_coneMat_eq_pow_of_flag (F := F) (r := r) (hb T' hle')
    (hb T hle)
  refine ⟨s₁ * s₃ * s₂ ^ r, fun ℒ g hg hℒ N hN hN₁ => ?_⟩
  have hne := matTorsion_restrict_comparison_ne_zero ℒ hN hT hT' (InSet T' A r) (InSet T A r)
    (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  have hne₁ := matTorsion_restrict_comparison_ne_zero (LocalSystem.trivial X F (Fin 1 → F)) hN₁
    hT hT' (InSet T' A 1) (InSet T A 1) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  obtain ⟨hM, hM', hf⟩ := chainMap_of_coneMat_mul_eq_zero _ _ _
    (mul_eq_zero_of_matTorsion_ne_zero hne)
  have hrel := isRelatedOn_flagRel hg hℒ
  have h₂ := hs₂ (restrictMat (InSet T' A 1) (InSet T' A 1) (d := fun n => n + 1)
      ((LocalSystem.trivial X F (Fin 1 → F)).boundaryMatrix T'))
    (restrictMat (InSet T A 1) (InSet T A 1) (d := fun n => n + 1)
      ((LocalSystem.trivial X F (Fin 1 → F)).boundaryMatrix T))
    (restrictMat (InSet T' A 1) (InSet T A 1) (d := id)
      fun k => (LocalSystem.trivial X F (Fin 1 → F)).comparisonMatrix T T' N k)
  have h₁ := hs₁ (restrictMat (InSet T' A r) (InSet T' A r) (d := fun n => n + 1)
      (ℒ.boundaryMatrix T'))
    (restrictMat (InSet T A r) (InSet T A r) (d := fun n => n + 1) (ℒ.boundaryMatrix T))
    (restrictMat (InSet T' A r) (InSet T A r) (d := id) fun k => ℒ.comparisonMatrix T T' N k)
  have h₃ := hs₃ (fun n a => g (a.1.toSingular (vertices n 0)))
    (fun n a => g (a.1.toSingular (vertices n 0))) (fun _ _ => hg _) (fun _ _ => hg _)
    (fun n => (restrictMat (InSet T' A r) (InSet T' A r) (d := fun n => n + 1)
      (ℒ.boundaryMatrix T') n).submatrix (e T' n) (e T' (n + 1)))
    (fun n => (restrictMat (InSet T A r) (InSet T A r) (d := fun n => n + 1)
      (ℒ.boundaryMatrix T) n).submatrix (e T n) (e T (n + 1)))
    (fun n => (restrictMat (InSet T' A r) (InSet T A r) (d := id)
      (fun k => ℒ.comparisonMatrix T T' N k) n).submatrix (e T' n) (e T n))
    (fun n => (restrictMat (InSet T' A 1) (InSet T' A 1) (d := fun n => n + 1)
      ((LocalSystem.trivial X F (Fin 1 → F)).boundaryMatrix T') n).submatrix
        (e₁ T' n) (e₁ T' (n + 1)))
    (fun n => (restrictMat (InSet T A 1) (InSet T A 1) (d := fun n => n + 1)
      ((LocalSystem.trivial X F (Fin 1 → F)).boundaryMatrix T) n).submatrix
        (e₁ T n) (e₁ T (n + 1)))
    (fun n => (restrictMat (InSet T' A 1) (InSet T A 1) (d := id)
      (fun k => (LocalSystem.trivial X F (Fin 1 → F)).comparisonMatrix T T' N k) n).submatrix
        (e₁ T' n) (e₁ T n))
    (fun n => by rw [submatrix_mul_equiv, hM]; rfl) (fun n => by rw [submatrix_mul_equiv, hM']; rfl)
    (fun n => by rw [submatrix_mul_equiv, submatrix_mul_equiv, hf])
    (fun n => isFlagBlock_of_related hg (ℒ.simplexBdry T' n)
      ((LocalSystem.trivial X F (Fin 1 → F)).simplexBdry T' n)
      fun l z hz => (hrel l).simplexBdry_mem hz)
    (fun n => isFlagBlock_of_related hg (ℒ.simplexBdry T n)
      ((LocalSystem.trivial X F (Fin 1 → F)).simplexBdry T n)
      fun l z hz => (hrel l).simplexBdry_mem hz)
    (fun n => isFlagBlock_of_related hg (ℒ.comparison T T' N n)
      ((LocalSystem.trivial X F (Fin 1 → F)).comparison T T' N n)
      fun l z hz => (hrel l).comparison_mem hT' hN hN₁ hz)
    (by rw [h₂]; exact mul_ne_zero (intUnit_cast_ne_zero _) hne₁)
  rw [h₂] at h₃
  rw [h₃] at h₁
  rw [eq_intUnit_cast_mul h₁]
  simp only [mul_pow, intUnit_cast_mul, Units.val_pow_eq_pow_val, Int.cast_pow]
  ring

open Classical in
include hg in
/-- **The boundary step.**  Where bases of determinant one make the transports upper
unitriangular, the torsion of the restricted comparison is that of the trivial coefficients. -/
theorem matTorsion_inSet_eq_trivial_of_flag {ℒ : LocalSystem F (Fin r → F) X}
    (hℒ : IsFlagOn ℒ g A) (hT : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t)
    (hT' : ∀ x ∈ A, ∃ t ∈ T'.faces, T'.carrier t ⊆ A ∧ x ∈ T'.carrier t) {N : ℕ}
    (hN : ℒ.IsFineFor T T' N) (hN' : (LocalSystem.trivial X F (Fin r → F)).IsFineFor T T' N)
    (hN₁ : (LocalSystem.trivial X F (Fin 1 → F)).IsFineFor T T' N) :
    matTorsion (coneMat
        (restrictMat (InSet T' A r) (InSet T' A r) (d := fun n => n + 1) (ℒ.boundaryMatrix T'))
        (restrictMat (InSet T A r) (InSet T A r) (d := fun n => n + 1) (ℒ.boundaryMatrix T))
        (restrictMat (InSet T' A r) (InSet T A r) (d := id)
          fun k => ℒ.comparisonMatrix T T' N k)) =
      matTorsion (coneMat
        (restrictMat (InSet T' A r) (InSet T' A r) (d := fun n => n + 1)
          ((LocalSystem.trivial X F (Fin r → F)).boundaryMatrix T'))
        (restrictMat (InSet T A r) (InSet T A r) (d := fun n => n + 1)
          ((LocalSystem.trivial X F (Fin r → F)).boundaryMatrix T))
        (restrictMat (InSet T' A r) (InSet T A r) (d := id)
          fun k => (LocalSystem.trivial X F (Fin r → F)).comparisonMatrix T T' N k)) := by
  obtain ⟨s, hs⟩ := exists_matTorsion_inSet_eq_pow (F := F) (r := r) T T' A hT hT'
  rw [hs ℒ g hg hℒ N hN hN₁, hs _ (fun _ => 1) (fun _ => det_one) (fun σ _ i j _ => ?_) N hN' hN₁]
  simp [LocalSystem.trivial, Matrix.one_apply]

end SpineCalculus

end
