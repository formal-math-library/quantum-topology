/-
Tests for the generators of the complex orientation.
-/
import Canon.AlgebraicTopology.ComplexGenerator
import Canon.Lemmas.ComparisonTheorems.FramingNumber.RealThom
import Canon.Lemmas.OpenCochains.ComplexOrientationTwo
import Canon.Lemmas.RelativeCohomology.BundleHomeomorph
import Canon.Lemmas.RelativeCohomology.EuclideanGenerator
import Canon.Lemmas.RelativeCohomology.OrientationInvariance
import Mathlib.RingTheory.Complex

/-!
# Tests for `AlgebraicTopology.relativeCohomology.complexGenerator`

* In dimension `1` the class is the class of the plane, read on `ℂ^1`, and it takes the value `1`
  on the square with the vertices `±1 ± i` run counterclockwise, so it is not zero.
* Complex conjugation, which reverses the complex orientation, changes its sign.
* In dimension `0` it is the unit class of the point.
* In dimension `2` it is the cross product of two classes of the plane.
* In every dimension it generates `H^{2n}(ℂ^n, ℂ^n ∖ 0; ℤ)`: every class is an integral multiple of
  it, in one way.  It takes the value `1` on the cube with the real coordinates
  `re z₁, im z₁, …, re zₙ, im zₙ`, and it is the generator that the orientation of the real basis
  `e₁, i e₁, …, eₙ, i eₙ` determines in the sense of
  `AlgebraicTopology.relativeCohomology.IsOrientationGenerator`.
-/

namespace AlgebraicTopology

open relativeCohomology ComparisonTheorems.FramingNumber

/-- The cross product of the unit class of a space with empty subset and a class of
degree `2` is the pull-back of that class along the projection. -/
theorem crossProduct_unitClass_left_two {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y}
    (hA : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A) :
      Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))))
    (hB : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B) :
      Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))))
    (hA0 : A = ∅) (b : relativeCohomology ℤ Y ℤ B 2) :
    crossProduct ℤ hA hB (unitClass ℤ hA0) b =
      map ℤ ℤ 2 ⟨Prod.snd, continuous_snd⟩ (mapsTo_snd_union_of_left_eq_empty hA0 B) b := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [crossProduct_apply,
    map_unitClass ℤ _ (Set.mapsTo_preimage Prod.fst A) (preimage_fst_eq_empty hA0) hA0,
    relativeCohomology.map_mk, relativeCohomology.map_mk, relativeCohomology.unitClass]
  have hcup : cochainCup (LinearMap.mul ℤ ℤ) 0 2 (functionCochain ℤ fun _ : X × Y => (1 : ℤ))
      (singularCochainMap ℤ ℤ 2 ⟨Prod.snd, continuous_snd⟩ ψ.1) =
        singularCochainMap ℤ ℤ 2 ⟨Prod.snd, continuous_snd⟩ ψ.1 := by
    funext s
    exact (cochainCup_const_left (LinearMap.mul ℤ ℤ) 2 1 _ s).trans (one_mul _)
  refine (triadCupProduct_mk_of_mem _ hA hB _ _ ?_).trans
    (congrArg Submodule.Quotient.mk (Subtype.ext hcup))
  show cochainCup (LinearMap.mul ℤ ℤ) 0 2 (functionCochain ℤ fun _ : X × Y => (1 : ℤ))
    (singularCochainMap ℤ ℤ 2 ⟨Prod.snd, continuous_snd⟩ ψ.1) ∈ _
  rw [hcup, preimage_fst_eq_empty hA0, Set.empty_union]
  exact singularCochainMap_mem_relativeCochains_of_mapsTo ℤ ℤ 2 _
    (Set.mapsTo_preimage Prod.snd B) ψ.2.1

/-- Pulling back twice is pulling back along any map equal to the composite. -/
theorem map_map_eq_of_comp_eq {n : ℕ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {S : Set X} {T : Set Y} {U : Set Z} {g : C(Y, Z)} {f : C(X, Y)}
    {h : C(X, Z)} (hg : Set.MapsTo g T U) (hf : Set.MapsTo f S T) (hh : Set.MapsTo h S U)
    (hgf : g.comp f = h) (c : relativeCohomology ℤ Z ℤ U n) :
    map ℤ ℤ n f hf (map ℤ ℤ n g hg c) = map ℤ ℤ n h hh c := by
  subst hgf
  exact map_map ℤ ℤ n g f hg hf c hh

/-- The coordinate of `ℂ^1` is not zero off the origin. -/
theorem mapsTo_complexCoord :
    Set.MapsTo (⟨fun z : Fin 1 → ℂ => z 0, continuous_apply 0⟩ : C(Fin 1 → ℂ, ℂ))
      ({0}ᶜ : Set (Fin 1 → ℂ)) ({0}ᶜ : Set ℂ) := fun z hz h0 =>
  hz (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)

/-- In dimension `1` the class is the class of the plane, read on `ℂ^1` through its
coordinate. -/
theorem complexGenerator_one :
    complexGenerator 1 = map ℤ ℤ 2 ⟨fun z : Fin 1 → ℂ => z 0, continuous_apply 0⟩
      mapsTo_complexCoord complexLineGenerator := by
  refine (congrArg (map ℤ ℤ 2 (complexSplitLast 0) (mapsTo_complexSplitLast 0))
    (crossProduct_unitClass_left_two (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
      (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)
      complexCompl_zero_eq_empty complexLineGenerator)).trans ?_
  exact map_map_eq_of_comp_eq (n := 2) _ _ mapsTo_complexCoord rfl _

/-- In dimension `0` the class is the unit class of the point. -/
theorem complexGenerator_zero :
    complexGenerator 0 = unitClass ℤ complexCompl_zero_eq_empty :=
  rfl

/-- The plane `ℝ^2` read as `ℂ^1`: `(a, b) ↦ a + b i`. -/
noncomputable def euclideanToComplex : C(Fin (1 + 1) → ℝ, Fin 1 → ℂ) :=
  ⟨fun p _ => Complex.equivRealProdCLM.symm (p 0, p 1), continuous_pi fun _ =>
    Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_apply 0).prodMk (continuous_apply 1))⟩

/-- The plane read as `ℂ^1` maps the complement of the origin to that of the origin. -/
theorem mapsTo_euclideanToComplex :
    Set.MapsTo euclideanToComplex ({0}ᶜ : Set (Fin (1 + 1) → ℝ)) ({0}ᶜ : Set (Fin 1 → ℂ)) :=
  fun p hp h => hp (funext fun i => by
    have h0 := congrFun h 0
    simp [euclideanToComplex] at h0
    fin_cases i
    exacts [h0.1, h0.2])

/-- Read on `ℝ^2` through `(a, b) ↦ a + b i`, the class of `ℂ^1` is the opposite of the canonical
generator `e_2` of `ℝ^2`, which takes the value `-1` on a square run counterclockwise: the
orientation is that of the basis `1`, `i`. -/
theorem complexGenerator_one_eq_euclideanGenerator :
    map ℤ ℤ 2 euclideanToComplex mapsTo_euclideanToComplex (complexGenerator 1) =
      -euclideanGenerator ℤ (1 + 1) := by
  have hk : Set.MapsTo (OpenCochains.complexCoords.comp
      (⟨fun z : Fin 1 → ℂ => z 0, continuous_apply 0⟩ : C(Fin 1 → ℂ, ℂ)))
      ({0}ᶜ : Set (Fin 1 → ℂ)) ({0}ᶜ : Set (Fin (1 + 1) → ℝ)) :=
    OpenCochains.mapsTo_complexCoords.comp mapsTo_complexCoord
  rw [complexGenerator_one, OpenCochains.complexLineGenerator_eq_map_neg_euclideanGenerator,
    map_map_eq_of_comp_eq OpenCochains.mapsTo_complexCoords mapsTo_complexCoord hk rfl]
  refine (map_map_eq_of_comp_eq (n := 2) _ _ (h := ContinuousMap.id _) (fun _ hx => hx) ?_ _).trans
    (LinearMap.congr_fun (map_id ℤ ℤ _ 2 fun _ hx => hx) _)
  ext p i
  fin_cases i <;> simp [OpenCochains.complexCoords, euclideanToComplex]

/-- The class takes the value `1` on the square with the vertices `±1 ± i` run
counterclockwise. -/
theorem evalChain_complexGenerator_one :
    evalChain ℤ ℤ (squareChain planeToEuclidean)
      singularChainBoundary_squareChain_planeToEuclidean_mem
      (map ℤ ℤ 2 euclideanToComplex mapsTo_euclideanToComplex (complexGenerator 1)) = 1 := by
  rw [complexGenerator_one_eq_euclideanGenerator, map_neg]
  exact neg_eq_iff_eq_neg.2 (evalChain_euclideanGenerator_two ℤ)

/-- The class is not zero. -/
theorem complexGenerator_one_ne_zero : complexGenerator 1 ≠ 0 := by
  intro h
  have h1 := evalChain_complexGenerator_one
  rw [h, map_zero, map_zero] at h1
  exact zero_ne_one h1

/-- Complex conjugation of `ℂ^1`, as a continuous map. -/
noncomputable def complexConjMap : C(Fin 1 → ℂ, Fin 1 → ℂ) :=
  ⟨fun z _ => starRingEnd ℂ (z 0), continuous_pi fun _ =>
    Complex.continuous_conj.comp (continuous_apply 0)⟩

/-- Complex conjugation maps the complement of the origin to itself. -/
theorem mapsTo_complexConjMap :
    Set.MapsTo complexConjMap ({0}ᶜ : Set (Fin 1 → ℂ)) ({0}ᶜ : Set (Fin 1 → ℂ)) :=
  fun z hz h => hz (funext fun i => by
    rw [Subsingleton.elim i 0]
    simpa [complexConjMap] using congrFun h 0)

/-- Complex conjugation of `ℂ^1` changes the sign of the class, so the class is tied to the
complex orientation. -/
theorem map_conj_complexGenerator_one :
    map ℤ ℤ 2 complexConjMap mapsTo_complexConjMap (complexGenerator 1) =
      -complexGenerator 1 := by
  let κ : C(Fin 1 → ℂ, Fin (1 + 1) → ℝ) :=
    OpenCochains.complexCoords.comp ⟨fun z => z 0, continuous_apply 0⟩
  let ρ : C(Fin (1 + 1) → ℝ, Fin (1 + 1) → ℝ) := ⟨reflectLast 1, (reflectLast 1).continuous⟩
  have hκ : Set.MapsTo κ ({0}ᶜ : Set (Fin 1 → ℂ)) ({0}ᶜ : Set (Fin (1 + 1) → ℝ)) :=
    OpenCochains.mapsTo_complexCoords.comp mapsTo_complexCoord
  have h1 : complexGenerator 1 = map ℤ ℤ 2 κ hκ (-euclideanGenerator ℤ (1 + 1)) := by
    rw [complexGenerator_one, OpenCochains.complexLineGenerator_eq_map_neg_euclideanGenerator]
    exact map_map_eq_of_comp_eq (n := 2) _ _ hκ rfl _
  have hcomp : κ.comp complexConjMap = ρ.comp κ := by
    ext z i
    fin_cases i <;>
      simp [κ, ρ, complexConjMap, OpenCochains.complexCoords, reflectLast_apply, Fin.last]
  have h2 : Set.MapsTo (κ.comp complexConjMap) ({0}ᶜ : Set (Fin 1 → ℂ))
      ({0}ᶜ : Set (Fin (1 + 1) → ℝ)) := hκ.comp mapsTo_complexConjMap
  have h3 : map ℤ ℤ (1 + 1) ρ (reflectLast 1).mapsTo_compl_zero (-euclideanGenerator ℤ (1 + 1)) =
      -(-euclideanGenerator ℤ (1 + 1)) := by
    rw [map_neg, map_reflectLast_euclideanGenerator]
  rw [h1, map_map_eq_of_comp_eq (n := 2) hκ mapsTo_complexConjMap h2 rfl, ← map_neg, ← h3]
  exact (map_map_eq_of_comp_eq (n := 2) _ _ h2 hcomp.symm _).symm

/-- In dimension `2` the class is the cross product of two copies of the class of the plane, with
no sign. -/
theorem complexGenerator_two_eq_crossProduct :
    complexGenerator 2 = map ℤ ℤ (2 + 2) OpenCochains.twoCoord OpenCochains.mapsTo_twoCoord
      (crossProduct ℤ (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
        (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)
        complexLineGenerator complexLineGenerator) := by
  rw [OpenCochains.complexLineGenerator_eq]
  exact OpenCochains.complexGenerator_two

/-- For every `n`, the class of `ℂ^n` is the generator of `H^{2n}(ℂ^n, ℂ^n ∖ 0; ℤ)` that the
orientation of the real basis `e₁, i e₁, …, eₙ, i eₙ` determines. -/
theorem isOrientationGenerator_complexGenerator (n : ℕ) :
    IsOrientationGenerator (2 * n) (realBasis (Pi.basisFun ℂ (Fin n))).orientation
      (complexGenerator n) := by
  have hm : Set.MapsTo (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ) : C(Fin n → ℂ, Fin n → ℂ))
      {0}ᶜ {0}ᶜ := fun _ hz => hz
  refine (isOrientationGenerator_realBasis_iff (Pi.basisFun ℂ (Fin n))
    (φ := ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) (fun z => ?_) hm _).2 ?_
  · exact ((Pi.basisFun ℂ (Fin n)).sum_equivFun z).symm
  · exact LinearMap.congr_fun (map_id ℤ ℤ _ (2 * n) hm) _

/-- For every `n`, the class of `ℂ^n` takes the value `1` on the cube `[-1, 1]^(2n)` of the real
coordinates `re z₁, im z₁, …, re zₙ, im zₙ`. -/
theorem evalChain_complexGenerator (n : ℕ) :
    evalChain ℤ ℤ (FurtherTheory.cubeChain (ContinuousMap.id (Fin (2 * n) → ℝ)))
      (FurtherTheory.singularChainBoundary_cubeChain_id_mem (2 * n))
      (map ℤ ℤ (2 * n) (complexOfReal n) (mapsTo_complexOfReal n) (complexGenerator n)) = 1 :=
  evalChain_complexGenerator_cubeChain n

/-- For every `n`, the class of `ℂ^n` is a generator: every class of `H^{2n}(ℂ^n, ℂ^n ∖ 0; ℤ)` is
an integral multiple of it, in one way. -/
theorem existsUnique_eq_smul_complexGenerator (n : ℕ)
    (c : relativeCohomology ℤ (Fin n → ℂ) ℤ ({0}ᶜ : Set (Fin n → ℂ)) (2 * n)) :
    ∃! r : ℤ, c = r • complexGenerator n := by
  have hu (r : ℤ) (h : c = r • complexGenerator n) :
      evalChain ℤ ℤ (FurtherTheory.cubeChain (ContinuousMap.id (Fin (2 * n) → ℝ)))
        (FurtherTheory.singularChainBoundary_cubeChain_id_mem (2 * n))
        (map ℤ ℤ (2 * n) (complexOfReal n) (mapsTo_complexOfReal n) c) = r := by
    rw [h, map_smul, map_smul, evalChain_complexGenerator, smul_eq_mul, mul_one]
  obtain ⟨φ, -, hφ⟩ := isOrientationGenerator_complexGenerator n
  obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_euclideanGenerator ℤ (2 * n)
    (map ℤ ℤ (2 * n) (⟨φ.symm, φ.symm.continuous⟩ : C(Fin (2 * n) → ℝ, Fin n → ℂ))
      φ.symm.mapsTo_compl_zero c)
  have hs : (-1 : ℤ) ^ (2 * n * (2 * n + 1) / 2) * (-1) ^ (2 * n * (2 * n + 1) / 2) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hc : c = (r * (-1) ^ (2 * n * (2 * n + 1) / 2)) • complexGenerator n := by
    rw [hφ, map_smul, smul_smul, mul_assoc, hs, mul_one, ← map_smul, ← hr]
    exact (map_map_of_comp_eq_id ℤ ℤ (2 * n) _ _ _ _
      (ContinuousMap.ext φ.symm_apply_apply) c).symm
  exact ⟨_, hc, fun s h => (hu s h).symm.trans (hu _ hc)⟩

end AlgebraicTopology
