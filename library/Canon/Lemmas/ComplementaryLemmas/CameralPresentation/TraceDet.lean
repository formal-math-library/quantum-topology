import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.Conjugation
import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.ResidueFields

/-!
# Invariant morphisms out of the scheme of `2 × 2` matrices

Over a field every morphism out of the scheme of `2 × 2` matrices that is invariant under
conjugation factors through trace and determinant (`eq_comp_companion`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj MatrixGroups

namespace ComplementaryLemmas.CameralPresentation

section Points

variable {k : Type u} [CommRing k] {T T' : Over (Spec (.of k))}

/-- The companion matrix of `X² - s X + p`. -/
def companionMatrix {R : Type*} [CommRing R] (s p : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, -p; 1, s]

/-- The matrix with columns `v` and `m v`. -/
def cyclicMatrix {R : Type*} [CommRing R] (m : Matrix (Fin 2) (Fin 2) R) (x y : R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![x, m 0 0 * x + m 0 1 * y; y, m 1 0 * x + m 1 1 * y]

theorem mul_cyclicMatrix {R : Type*} [CommRing R] (m : Matrix (Fin 2) (Fin 2) R) (x y : R) :
    m * cyclicMatrix m x y = cyclicMatrix m x y * companionMatrix m.trace m.det := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicMatrix, companionMatrix, Matrix.mul_apply, Matrix.trace_fin_two,
      Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

theorem conj_eq_iff {R : Type*} [CommRing R] {g : GL (Fin 2) R} {m n : Matrix (Fin 2) (Fin 2) R} :
    conj g m = n ↔ g.1 * m = n * g.1 := by
  constructor
  · rintro rfl
    simp [conj, mul_assoc]
  · intro h
    rw [conj, h, mul_assoc, Units.mul_inv, mul_one]

/-- A matrix with a cyclic vector is conjugate to its companion matrix. -/
theorem conj_companionMatrix {R : Type*} [CommRing R] (m : Matrix (Fin 2) (Fin 2) R) (x y : R)
    (h : IsUnit (cyclicMatrix m x y).det) :
    conj (Matrix.GeneralLinearGroup.mk'' _ h) (companionMatrix m.trace m.det) = m := by
  exact conj_eq_iff.2 (mul_cyclicMatrix m x y).symm

/-- The diagonal matrix with entries `d` and `1`. -/
def dilation {R : Type*} [CommRing R] (d : Rˣ) : GL (Fin 2) R :=
  Matrix.GeneralLinearGroup.mk'' !![(d : R), 0; 0, 1] (by simp [Matrix.det_fin_two])

theorem conj_dilation {R : Type*} [CommRing R] (d : Rˣ) (a : R) :
    conj (dilation d) !![a, 1; 0, a] = !![a, (d : R); 0, a] := by
  rw [conj_eq_iff]
  change !![(d : R), 0; 0, 1] * _ = _ * !![(d : R), 0; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem map_upper {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : R) :
    (!![a, b; 0, a] : Matrix (Fin 2) (Fin 2) R).map φ = !![φ a, φ b; 0, φ a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

variable (k) in
/-- The trace and the determinant of a matrix. -/
def invariants : matrices k ⟶ specOver k (MvPolynomial (Fin 2) k) :=
  ofCoords ![(toMatrix (𝟙 (matrices k))).trace, (toMatrix (𝟙 (matrices k))).det]

theorem coords_comp_invariants (m : T ⟶ matrices k) :
    coords (m ≫ invariants k) = ![(toMatrix m).trace, (toMatrix m).det] := by
  have h : toMatrix m = (toMatrix (𝟙 (matrices k))).map (pullFunctions m) := by
    rw [← toMatrix_comp, Category.comp_id]
  funext i
  rw [coords_comp, invariants, coords_ofCoords, h]
  fin_cases i <;> simp [Matrix.trace_fin_two, Matrix.det_fin_two]

variable (k) in
/-- The companion matrix, as a section of trace and determinant. -/
def companion : specOver k (MvPolynomial (Fin 2) k) ⟶ matrices k :=
  ofMatrix (companionMatrix (coords (𝟙 _) 0) (coords (𝟙 _) 1))

theorem toMatrix_comp_companion (f : T ⟶ specOver k (MvPolynomial (Fin 2) k)) :
    toMatrix (f ≫ companion k) = companionMatrix (coords f 0) (coords f 1) := by
  have h (i) : coords f i = pullFunctions f (coords (𝟙 _) i) := by
    rw [← coords_comp, Category.comp_id]
  rw [toMatrix_comp, companion, toMatrix_ofMatrix, h, h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companionMatrix]

theorem companion_comp_invariants : companion k ≫ invariants k = 𝟙 _ := by
  apply coords_injective
  rw [coords_comp_invariants, ← Category.id_comp (companion k), toMatrix_comp_companion]
  funext i
  fin_cases i <;> simp [companionMatrix, Matrix.trace_fin_two, Matrix.det_fin_two]

theorem conjugation_comp_invariants :
    conjugation k ≫ invariants k = snd (generalLinear k) (matrices k) ≫ invariants k := by
  apply coords_injective
  rw [coords_comp_invariants, coords_comp_invariants, ← Category.id_comp (conjugation k),
    toMatrix_comp_conjugation, Category.id_comp, Category.id_comp, conj, Matrix.trace_units_conj,
    Matrix.det_units_conj]

theorem comp_ofMatrix (t : T' ⟶ T) (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) :
    t ≫ ofMatrix (k := k) m = ofMatrix (m.map (pullFunctions t)) :=
  toMatrix_injective (by rw [toMatrix_comp, toMatrix_ofMatrix, toMatrix_ofMatrix])

/-- A morphism invariant under conjugation has the same value at conjugate matrices. -/
theorem ofMatrix_conj_comp {Z : Over (Spec (.of k))} {ψ : matrices k ⟶ Z}
    (hψ : conjugation k ≫ ψ = snd _ _ ≫ ψ) (g : GL (Fin 2) Γ(T.left, ⊤))
    (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) : ofMatrix (conj g m) ≫ ψ = ofMatrix m ≫ ψ := by
  have h : ofMatrix (conj g m) = lift (ofGL g) (ofMatrix m) ≫ conjugation k :=
    toMatrix_injective (by
      rw [toMatrix_comp_conjugation, lift_fst, lift_snd, toGL_ofGL, toMatrix_ofMatrix,
        toMatrix_ofMatrix])
  rw [h, Category.assoc, hψ, lift_snd_assoc]

theorem ofMatrix_comp_of_cyclic {Z : Over (Spec (.of k))} {ψ : matrices k ⟶ Z}
    (hψ : conjugation k ≫ ψ = snd _ _ ≫ ψ) (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤))
    (x y : Γ(T.left, ⊤)) (h : IsUnit (cyclicMatrix m x y).det) :
    ofMatrix m ≫ ψ = ofMatrix (companionMatrix m.trace m.det) ≫ ψ := by
  conv_lhs => rw [← conj_companionMatrix m x y h]
  exact ofMatrix_conj_comp hψ _ _

end Points

section Field

/-- The elements of a ring as functions on its spectrum. -/
def specFunctions (A : Type u) [CommRing A] : A →+* Γ(Spec (.of A), ⊤) :=
  (Scheme.ΓSpecIso (.of A)).inv.hom

theorem appTop_specFunctions {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    (Spec.map (CommRingCat.ofHom φ)).appTop.hom (specFunctions A a) = specFunctions B (φ a) :=
  congrArg (fun f => f.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm

variable {k : Type u} [CommRing k] {K : Type u} [Field K] (q : Spec (.of K) ⟶ Spec (.of k))

/-- An invariant morphism has the same value at a scalar matrix and at the Jordan block with the
same eigenvalue. -/
theorem ofMatrix_scalar_comp {Z : Over (Spec (.of k))} {ψ : matrices k ⟶ Z}
    (hψ : conjugation k ≫ ψ = snd _ _ ≫ ψ) (a : K) :
    (ofMatrix (T := Over.mk q) !![specFunctions K a, 0; 0, specFunctions K a]) ≫ ψ =
      ofMatrix !![specFunctions K a, 1; 0, specFunctions K a] ≫ ψ := by
  let F := FractionRing (PowerSeries K)
  have hc : (PowerSeries.constantCoeff (R := K)).comp (algebraMap K (PowerSeries K)) =
      RingHom.id K := RingHom.ext fun a => PowerSeries.constantCoeff_C a
  let P : Over (Spec (.of k)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (PowerSeries K))) ≫ q)
  let E : Over (Spec (.of k)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K F)) ≫ q)
  let s : E ⟶ P := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) F))) (by
    change _ ≫ _ ≫ q = _ ≫ q
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq])
  let r : E ⟶ Over.mk q := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K F))) rfl
  let o : Over.mk q ⟶ P :=
    Over.homMk (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K)))) (by
      change _ ≫ _ ≫ q = q
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, CommRingCat.ofHom_id,
        Spec.map_id, Category.id_comp])
  let n : Matrix (Fin 2) (Fin 2) Γ(P.left, ⊤) :=
    !![specFunctions _ (PowerSeries.C a), specFunctions _ PowerSeries.X; 0,
      specFunctions _ (PowerSeries.C a)]
  have h : s ≫ ofMatrix n ≫ ψ =
      r ≫ ofMatrix !![specFunctions K a, 1; 0, specFunctions K a] ≫ ψ := by
    have hX : algebraMap (PowerSeries K) F PowerSeries.X ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries K) F)).2 PowerSeries.X_ne_zero
    let d : Γ(E.left, ⊤)ˣ := (hX.isUnit.map (specFunctions F)).unit
    have h1 : pullFunctions s (specFunctions _ (PowerSeries.C a)) =
        specFunctions F (algebraMap K F a) :=
      (appTop_specFunctions _ _).trans (congrArg _ (IsScalarTower.algebraMap_apply K _ F a).symm)
    have h2 : pullFunctions s (specFunctions _ PowerSeries.X) = d := appTop_specFunctions _ _
    have h3 : pullFunctions r (specFunctions _ a) = specFunctions F (algebraMap K F a) :=
      appTop_specFunctions _ _
    rw [← Category.assoc, ← Category.assoc, comp_ofMatrix, comp_ofMatrix, map_upper, map_upper,
      h1, h2, h3, map_one, ← conj_dilation, ofMatrix_conj_comp hψ]
  have h' := constantCoeff_comp_eq (congrArg CommaMorphism.left h)
  have e : o ≫ ofMatrix n = ofMatrix !![specFunctions K a, 0; 0, specFunctions K a] := by
    have h1 : pullFunctions o (specFunctions _ (PowerSeries.C a)) = specFunctions K a :=
      (appTop_specFunctions _ _).trans (congrArg _ (congrArg (fun φ => φ a) hc))
    have h2 : pullFunctions o (specFunctions _ PowerSeries.X) = 0 :=
      (appTop_specFunctions _ _).trans (by simp)
    rw [comp_ofMatrix, map_upper, h1, h2]
  rw [← e, Category.assoc]
  exact Over.OverMorphism.ext h'

/-- An invariant morphism has the same value at a matrix over a field and at its companion
matrix. -/
theorem ofMatrix_comp_companionMatrix {Z : Over (Spec (.of k))} {ψ : matrices k ⟶ Z}
    (hψ : conjugation k ≫ ψ = snd _ _ ≫ ψ) (m : Matrix (Fin 2) (Fin 2) Γ((Over.mk q).left, ⊤)) :
    ofMatrix m ≫ ψ = ofMatrix (companionMatrix m.trace m.det) ≫ ψ := by
  have hs : Function.Surjective (specFunctions K) :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2
  have hu (x : K) (hx : x ≠ 0) : IsUnit (specFunctions K x) := hx.isUnit.map _
  obtain ⟨a, ha⟩ := hs (m 0 0)
  obtain ⟨b, hb⟩ := hs (m 0 1)
  obtain ⟨c, hc⟩ := hs (m 1 0)
  obtain ⟨d, hd⟩ := hs (m 1 1)
  by_cases h1 : c = 0
  · by_cases h2 : b = 0
    · by_cases h3 : a = d
      · have hm : m = !![specFunctions K a, 0; 0, specFunctions K a] := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [← ha, ← hb, ← hc, ← hd, h1, h2, h3]
        rw [hm, ofMatrix_scalar_comp q hψ, ofMatrix_comp_of_cyclic hψ _ 0 1]
        · simp [Matrix.trace_fin_two, Matrix.det_fin_two]
        · simp [cyclicMatrix, Matrix.det_fin_two]
      · refine ofMatrix_comp_of_cyclic hψ m 1 1 ?_
        have : (cyclicMatrix m 1 1).det = specFunctions K (d - a) := by
          simp [cyclicMatrix, Matrix.det_fin_two, ← ha, ← hb, ← hc, ← hd, h1, h2]
        rw [this]
        exact hu _ (sub_ne_zero.2 (Ne.symm h3))
    · refine ofMatrix_comp_of_cyclic hψ m 0 1 ?_
      have : (cyclicMatrix m 0 1).det = specFunctions K (-b) := by
        simp [cyclicMatrix, Matrix.det_fin_two, ← hb]
      rw [this]
      exact hu _ (neg_ne_zero.2 h2)
  · refine ofMatrix_comp_of_cyclic hψ m 1 0 ?_
    have : (cyclicMatrix m 1 0).det = specFunctions K c := by
      simp [cyclicMatrix, Matrix.det_fin_two, ← hc]
    rw [this]
    exact hu _ h1

end Field

/-- Over a field, a morphism out of the scheme of matrices that is invariant under conjugation
factors through trace and determinant. The target need not be separated. -/
theorem eq_comp_companion {k : Type u} [Field k] {Z : Over (Spec (.of k))} {ψ : matrices k ⟶ Z}
    (hψ : conjugation k ≫ ψ = snd _ _ ≫ ψ) : ψ = invariants k ≫ companion k ≫ ψ := by
  have hr : IsReduced (matrices k).left :=
    inferInstanceAs (IsReduced (Spec (.of (MvPolynomial (Fin 2 × Fin 2) k))))
  refine Over.OverMorphism.ext (hom_ext_of_residueFields fun y => ?_)
  let K := (matrices k).left.residueField y
  let q : Spec (.of K) ⟶ Spec (.of k) :=
    (matrices k).left.fromSpecResidueField y ≫ (matrices k).hom
  let t : Over.mk q ⟶ matrices k := Over.homMk ((matrices k).left.fromSpecResidueField y) rfl
  have h : t ≫ ψ = t ≫ invariants k ≫ companion k ≫ ψ := by
    have ht : t = ofMatrix (toMatrix t) := toMatrix_injective (toMatrix_ofMatrix _).symm
    have hc : t ≫ invariants k ≫ companion k =
        ofMatrix (companionMatrix (toMatrix t).trace (toMatrix t).det) := toMatrix_injective (by
      rw [← Category.assoc, toMatrix_comp_companion, coords_comp_invariants, toMatrix_ofMatrix]
      rfl)
    rw [← Category.assoc (invariants k), ← Category.assoc, hc]
    conv_lhs => rw [ht]
    exact ofMatrix_comp_companionMatrix q hψ _
  exact congrArg CommaMorphism.left h

end ComplementaryLemmas.CameralPresentation
