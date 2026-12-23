/-
The charts of the chains inside projective space.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ChartRing
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ProjPoints
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Plücker coordinates of chains

The products of the minors of the frame matrices of a chain, one minor for each member, embed
each chart of chains as a closed subscheme of a standard open subset of projective space; the
morphisms from two charts agree exactly where the chains agree.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization Submodule

attribute [local instance] MvPolynomial.gradedAlgebra

namespace CautisKamnitzer

open Chain

variable {A B : Type} [CommRing A] [CommRing B] {N n m : ℕ}


/-- The products of minors indexed by the tuples `fr`. -/
def minorCoords (fr : Fin (m + 1) → Frame N n)
    (M : ∀ i : Fin (n + 1), Matrix (Fin 2 × Fin N) (Fin (i : ℕ)) A) (b : Fin (m + 1)) : A :=
  ∏ i, ((M i).submatrix (fr b i) id).det

theorem map_minorCoords (φ : A →+* B) (fr : Fin (m + 1) → Frame N n)
    (M : ∀ i : Fin (n + 1), Matrix (Fin 2 × Fin N) (Fin (i : ℕ)) A) :
    φ ∘ minorCoords fr M = minorCoords fr fun i => (M i).map φ := by
  funext b
  simp only [Function.comp_apply, minorCoords, map_prod, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.submatrix_map]

theorem minorCoords_eq_mul {fr : Fin (m + 1) → Frame N n} {L : Chain A N n}
    {s : Frame N n} {b : Fin (m + 1)}
    {M M' : ∀ i : Fin (n + 1), Matrix (Fin 2 × Fin N) (Fin (i : ℕ)) A}
    (hM : ∀ i, (L.space i).IsFrameMatrix (s i) (M i))
    (hM' : ∀ i, (L.space i).IsFrameMatrix (fr b i) (M' i)) :
    IsUnit (minorCoords fr M b) ∧
      minorCoords fr M = fun d => minorCoords fr M b * minorCoords fr M' d := by
  refine ⟨IsUnit.prod_iff.2 fun i _ => (hM i).isUnit_det (hM' i), funext fun d => ?_⟩
  rw [minorCoords, minorCoords, minorCoords, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_lhs => rw [← (hM' i).eq_mul_submatrix (hM i).col_mem]
  rw [Matrix.submatrix_mul _ _ (fr d i) id id Function.bijective_id, Matrix.submatrix_id_id,
    Matrix.det_mul, mul_comm]

variable (fr : Fin (m + 1) → Frame N n)

/-- The coordinates on the chart of `fr a`. -/
def chartCoords (a : Fin (m + 1)) : Fin (m + 1) → ChartRing (fr a) :=
  minorCoords fr (chartMatrix (fr a))

theorem chartCoords_self (a : Fin (m + 1)) : chartCoords fr a a = 1 := by
  rw [chartCoords, minorCoords]
  exact Finset.prod_eq_one fun i _ => by
    rw [(isFrameMatrix_universalChain (fr a) i).1, Matrix.det_one]

theorem isUnit_chartCoords_self (a : Fin (m + 1)) : IsUnit (chartCoords fr a a) := by
  rw [chartCoords_self]
  exact isUnit_one

/-- The homogeneous fractions restricted to the chart of `fr a`. -/
def chartHom (a : Fin (m + 1)) :
    Away (projGrading m) (X a : MvPolynomial (Fin (m + 1)) ℂ) →+* ChartRing (fr a) :=
  pointHom (chartCoords fr a) (X a) (by rw [aeval_X]; exact isUnit_chartCoords_self fr a)

variable {fr}

theorem chartHom_surjective (hfr : Function.Surjective fr) (a : Fin (m + 1)) :
    Function.Surjective (chartHom fr a) := by
  have hu : IsUnit (aeval (chartCoords fr a) (X a : MvPolynomial (Fin (m + 1)) ℂ)) := by
    rw [aeval_X]
    exact isUnit_chartCoords_self fr a
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← RingHom.mem_range]
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨_, pointHom_algebraMap (chartCoords fr a) (X a) hu r⟩
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    obtain ⟨i, c, r⟩ := v
    obtain ⟨b, hb⟩ := hfr (Function.update (fr a) i (Function.update (fr a i) r c))
    have hc : chartCoords fr a b = chartMatrix (fr a) i c r := by
      rw [chartCoords, minorCoords, Finset.prod_eq_single i]
      · rw [hb, Function.update_self]
        exact (isFrameMatrix_universalChain (fr a) i).det_update r c
      · intro j _ hj
        rw [hb, Function.update_of_ne hj, (isFrameMatrix_universalChain (fr a) j).1,
          Matrix.det_one]
      · exact fun h => absurd (Finset.mem_univ i) h
    have h := pointHom_mk (chartCoords fr a) (X_mem_grading a) hu 1 (X b)
      (by simpa using X_mem_grading b)
    simp only [pow_one, aeval_X, chartCoords_self, mul_one, hc] at h
    exact ⟨_, h⟩

variable (fr)

/-- The morphism from the chart of `fr a` into projective space. -/
def chartPlucker (a : Fin (m + 1)) : Spec (.of (ChartRing (fr a))) ⟶ Proj (projGrading m) :=
  toProj (chartCoords fr a) a (isUnit_chartCoords_self fr a)

theorem chartPlucker_eq (a : Fin (m + 1)) :
    chartPlucker fr a = Spec.map (CommRingCat.ofHom (chartHom fr a)) ≫
      Proj.awayι (projGrading m) (X a) (X_mem_grading a) Nat.one_pos :=
  rfl

theorem chartPlucker_over (a : Fin (m + 1)) :
    chartPlucker fr a ≫ (complexProjectiveSpace m).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (ChartRing (fr a)))) :=
  toProj_over _ _ _

theorem chartPlucker_preimage (a b : Fin (m + 1)) :
    chartPlucker fr a ⁻¹ᵁ Proj.basicOpen (projGrading m) (X b) =
      PrimeSpectrum.basicOpen (chartCoords fr a b) :=
  toProj_preimage _ _ _ _

variable {fr}

theorem isClosedImmersion_chartHom (hfr : Function.Surjective fr) (a : Fin (m + 1)) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (chartHom fr a))) :=
  IsClosedImmersion.spec_of_surjective _ (chartHom_surjective hfr a)

variable [Algebra ℂ A]

/-- The frame matrices of a point of a chart. -/
theorem isFrameMatrix_map_universalChain {s : Frame N n} (ψ : ChartRing s →ₐ[ℂ] A)
    (i : Fin (n + 1)) :
    (((universalChain s).map ψ.toRingHom).space i).IsFrameMatrix (s i)
      ((chartMatrix s i).map ψ.toRingHom) :=
  (isFrameMatrix_universalChain s i).coordMap ψ.toRingHom

theorem specMap_chartPlucker_eq_of_map_eq {a b : Fin (m + 1)} {ψ : ChartRing (fr a) →ₐ[ℂ] A}
    {ψ' : ChartRing (fr b) →ₐ[ℂ] A}
    (h : (universalChain (fr a)).map ψ.toRingHom = (universalChain (fr b)).map ψ'.toRingHom) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartPlucker fr a =
      Spec.map (CommRingCat.ofHom ψ'.toRingHom) ≫ chartPlucker fr b := by
  have hM := isFrameMatrix_map_universalChain ψ
  have hM' := isFrameMatrix_map_universalChain ψ'
  rw [h] at hM
  obtain ⟨hu, he⟩ := minorCoords_eq_mul hM hM'
  rw [← map_minorCoords] at he hu
  rw [← map_minorCoords] at he
  rw [chartPlucker, chartPlucker, specMap_toProj, specMap_toProj,
    toProj_eq (ψ ∘ chartCoords fr a) a b _ hu,
    ← toProj_mul_left (ψ' ∘ chartCoords fr b) b ((isUnit_chartCoords_self fr b).map ψ') hu]
  exact toProj_congr he b hu

theorem map_universalChain_eq_of_specMap_eq (hfr : Function.Surjective fr) {a b : Fin (m + 1)}
    {ψ : ChartRing (fr a) →ₐ[ℂ] A} {ψ' : ChartRing (fr b) →ₐ[ℂ] A}
    (h : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartPlucker fr a =
      Spec.map (CommRingCat.ofHom ψ'.toRingHom) ≫ chartPlucker fr b) :
    (universalChain (fr a)).map ψ.toRingHom = (universalChain (fr b)).map ψ'.toRingHom := by
  have hu : IsUnit (ψ (chartCoords fr a b)) := by
    have h1 := congrArg (fun g => g ⁻¹ᵁ Proj.basicOpen (projGrading m) (X b)) h
    simp only [chartPlucker, specMap_toProj, toProj_preimage, Function.comp_apply,
      chartCoords_self, map_one, PrimeSpectrum.basicOpen_one] at h1
    by_contra hnu
    obtain ⟨P, hP, hmem⟩ := exists_max_ideal_of_mem_nonunits hnu
    exact (h1 ▸ TopologicalSpace.Opens.mem_top _ :
      (⟨P, hP.isPrime⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen (ψ (chartCoords fr a b))) hmem
  have hunit (i : Fin (n + 1)) :
      IsUnit (((chartMatrix (fr a) i).map ψ.toRingHom).submatrix (fr b i) id).det := by
    have h2 : IsUnit ((ψ.toRingHom ∘ minorCoords fr (chartMatrix (fr a))) b) := hu
    rw [map_minorCoords] at h2
    exact IsUnit.prod_iff.1 h2 i (Finset.mem_univ i)
  obtain ⟨ψ'', h''⟩ := exists_map_universalChain_eq (s := fr b)
    (L := (universalChain (fr a)).map ψ.toRingHom)
    fun i => ((isFrameMatrix_map_universalChain ψ i).isFramed_iff).2 (hunit i)
  have h3 := (specMap_chartPlucker_eq_of_map_eq h''.symm).symm.trans h
  have := isClosedImmersion_chartHom hfr b
  rw [chartPlucker_eq, ← Category.assoc, ← Category.assoc, cancel_mono, cancel_mono] at h3
  have h4 : ψ'' = ψ' := AlgHom.ext fun x =>
    congrArg (fun f : CommRingCat.of _ ⟶ CommRingCat.of A => f.hom x) (Spec.map_injective h3)
  rw [← h'', h4]

end CautisKamnitzer
