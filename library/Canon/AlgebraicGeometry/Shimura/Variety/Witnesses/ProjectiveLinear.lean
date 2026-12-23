/-
Over the finite adèles of the rational numbers every element of `PGL₂` is the class of a matrix.
-/
import Canon.AlgebraicGeometry.Shimura.ConnectedDatum.Sanity
import Canon.Lemmas.ComplementaryLemmas.Shimura.IdeleSigns

/-!
# `GL₂ → PGL₂` over the finite adèles

The group `PGL₂` over `ℚ` is the special orthogonal group `soq` of `y² + x z`, and `adGL` is the map
`GL₂ → PGL₂`.

* `ComplementaryLemmas.ProjectiveLinear.exists_adGL_eq`: every element `x` of `PGL₂` over the finite adèles
  is the class of a matrix. At every place the determinant of the matrix is, up to sign, a corner
  entry of `x` that is not in the maximal ideal.
* `ComplementaryLemmas.ProjectiveLinear.signGroup`: the classes of the matrices with determinant in the
  subgroup `ComplementaryLemmas.IdeleSigns.signs` of the finite idèles. It contains the rational elements,
  the commutators, the classes of matrices of determinant one and a neighbourhood of the identity,
  and it is not everything (`exists_notMem_signGroup`).
-/

open IsDedekindDomain HeightOneSpectrum ShimuraDatum.ConnectedDatumSanity.GL2Model CategoryTheory
open scoped FiniteAdeleRing
open Matrix (GeneralLinearGroup)

noncomputable section

namespace ComplementaryLemmas.ProjectiveLinear

section Ring

variable {S : Type} [CommRing S]

/-- The products of opposite corner entries of an element of `PGL₂` are given by the middle
entry. -/
theorem corner_mul_corner [Algebra ℚ S] (x : soq S) :
    4 * (mat x 0 0 * mat x 2 2) = (mat x 1 1 + 1) ^ 2 ∧
      4 * (mat x 0 2 * mat x 2 0) = (mat x 1 1 - 1) ^ 2 := by
  obtain ⟨T, f, hf, -, (g : GL (Fin 2) T), hg⟩ := adNat_locally_surjective (.of ℚ S) x
  have hδ := detInv_mul_det g
  set a : T := (g : Matrix (Fin 2) (Fin 2) T) 0 0
  set b : T := (g : Matrix (Fin 2) (Fin 2) T) 0 1
  set c : T := (g : Matrix (Fin 2) (Fin 2) T) 1 0
  set d : T := (g : Matrix (Fin 2) (Fin 2) T) 1 1
  set δ : T := detInv g
  have h : ∀ i j, f.hom (mat x i j) = adMat a b c d δ i j := fun i j =>
    (congrArg (fun y : soq T => mat y i j) hg).symm
  have h00 : f.hom (mat x 0 0) = δ * a ^ 2 := by simp [h, adMat]
  have h02 : f.hom (mat x 0 2) = -(δ * b ^ 2) := by simp [h, adMat]
  have h11 : f.hom (mat x 1 1) = δ * (a * d + b * c) := by simp [h, adMat]
  have h20 : f.hom (mat x 2 0) = -(δ * c ^ 2) := by simp [h, adMat]
  have h22 : f.hom (mat x 2 2) = δ * d ^ 2 := by simp [h, adMat]
  constructor <;> apply hf.injective
  · change f.hom (4 * (mat x 0 0 * mat x 2 2)) = f.hom ((mat x 1 1 + 1) ^ 2)
    rw [map_mul, map_mul, map_pow, map_add, map_one, map_ofNat, h00, h22, h11]
    linear_combination (4 * δ * a * d - (δ * (a * d - b * c) - 1)) * hδ
  · change f.hom (4 * (mat x 0 2 * mat x 2 0)) = f.hom ((mat x 1 1 - 1) ^ 2)
    rw [map_mul, map_mul, map_pow, map_sub, map_one, map_ofNat, h02, h20, h11]
    linear_combination (-(4 * δ * b * c + (δ * (a * d - b * c) - 1))) * hδ

/-- The matrix `e + (1 - e) w` of an idempotent `e`, where `w` exchanges the two coordinates. -/
def swap (e : S) (he : e * e = e) : GL (Fin 2) S :=
  have h : !![e, 1 - e; 1 - e, e] * !![e, 1 - e; 1 - e, e] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination 2 * he | linear_combination -2 * he
  ⟨!![e, 1 - e; 1 - e, e], !![e, 1 - e; 1 - e, e], h, h⟩

/-- The determinant of `swap e`. -/
theorem det_swap (e : S) (he : e * e = e) :
    ((swap e he : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S).det = 2 * e - 1 := by
  rw [swap, Matrix.det_fin_two_of]
  ring

/-- The class of `swap e` in `PGL₂`. -/
theorem mat_adGL_swap (e : S) (he : e * e = e) :
    mat (adGL S (swap e he)) = !![e, 0, 1 - e; 0, 2 * e - 1, 0; 1 - e, 0, e] := by
  rw [mat_adGL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adMat, swap, detInv, Matrix.det_fin_two_of] <;>
    first
      | linear_combination (2 * e + 1) * he
      | linear_combination -2 * (2 * e - 1) * he
      | linear_combination -(2 * e - 3) * he
      | linear_combination -(2 * e - 1) * he
      | linear_combination 2 * (2 * e - 1) * he

/-- A matrix whose class in `PGL₂` is trivial has a square as determinant. -/
theorem exists_det_eq_mul_self [Algebra ℚ S] (g : GL (Fin 2) S) (hg : adGL S g = 1) :
    ∃ u : Sˣ, GeneralLinearGroup.det g = u * u := by
  obtain ⟨h01, -, h00⟩ := isScalarG_of_adGL g hg
  have hdet : (GeneralLinearGroup.det g : S) =
      (g : Matrix (Fin 2) (Fin 2) S) 0 0 * (g : Matrix (Fin 2) (Fin 2) S) 0 0 := by
    rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h01, ← h00, zero_mul, sub_zero]
  have hunit : IsUnit ((g : Matrix (Fin 2) (Fin 2) S) 0 0) := by
    refine isUnit_of_mul_isUnit_left (y := (g : Matrix (Fin 2) (Fin 2) S) 0 0) ?_
    rw [← hdet]
    exact Units.isUnit _
  exact ⟨hunit.unit, Units.ext hdet⟩

/-- An element of `PGL₂` with a unit in the first corner is the class of a matrix whose determinant
is that unit. -/
theorem exists_adGL_eq_of_corner [Algebra ℚ S] (y : soq S) (τ : Sˣ) (hy : mat y 0 0 = τ) :
    ∃ g : GL (Fin 2) S, adGL S g = y ∧ GeneralLinearGroup.det g = τ := by
  refine ⟨lG (-(mat y 1 0) * (τ⁻¹ : Sˣ)) * dG τ *
    uG (-(mat y 0 1) * (τ⁻¹ : Sˣ) * (algebraMap ℚ S 2⁻¹)), ?_, Units.ext ?_⟩
  · rw [map_mul, map_mul, adGL_lG, adGL_dG, adGL_uG, ← corner_decomp y τ hy]
  · simp [lG, dG, uG, Matrix.det_fin_two_of]

/-- An element `x` of `PGL₂` that has a unit in the first corner after exchanges of coordinates
along two idempotents is the class of a matrix. -/
theorem exists_adGL_eq_of_swap [Algebra ℚ S] (x : soq S) {e f : S} (he : e * e = e)
    (hf : f * f = f) (τ : Sˣ)
    (hτ : e * f * mat x 0 0 + e * (1 - f) * mat x 0 2 + (1 - e) * f * mat x 2 0 +
      (1 - e) * (1 - f) * mat x 2 2 = τ) :
    ∃ g : GL (Fin 2) S, adGL S g = x ∧
      (GeneralLinearGroup.det g : S) = (2 * e - 1) * τ * (2 * f - 1) := by
  have hy : mat (adGL S (swap e he) * x * adGL S (swap f hf)) 0 0 = τ := by
    rw [← hτ]
    change (mat (adGL S (swap e he)) * mat x * mat (adGL S (swap f hf))) 0 0 = _
    rw [mat_adGL_swap, mat_adGL_swap]
    simp [Matrix.mul_apply, Fin.sum_univ_three, -Matrix.cons_mul]
    ring
  obtain ⟨g, hg, hdet⟩ := exists_adGL_eq_of_corner _ τ hy
  have hs : ∀ (e : S) (he : e * e = e), swap e he * swap e he = 1 := fun e he =>
    Units.ext (swap e he).mul_inv
  refine ⟨swap e he * g * swap f hf, ?_, ?_⟩
  · rw [map_mul, map_mul, hg]
    calc _ = adGL S (swap e he) * adGL S (swap e he) * x *
          (adGL S (swap f hf) * adGL S (swap f hf)) := by group
      _ = x := by rw [← map_mul, ← map_mul, hs, hs, map_one, one_mul, mul_one]
  · rw [map_mul, map_mul, hdet, Units.val_mul, Units.val_mul]
    exact congrArg₂ (fun a b => a * (τ : S) * b) (det_swap e he) (det_swap f hf)

end Ring

section Ideles

/-- At every place one of the four corner entries of an element of `PGL₂` is not in the maximal
ideal. -/
theorem exists_one_le_valued (x : soq 𝔸ᶠ[ℤ, ℚ]) (v : HeightOneSpectrum ℤ) :
    ∃ i j : Fin 3, i ≠ 1 ∧ j ≠ 1 ∧ 1 ≤ Valued.v (mat x i j v) := by
  by_contra! h
  have : CharZero (v.adicCompletion ℚ) := algebraRat.charZero _
  obtain ⟨h1, h2⟩ := corner_mul_corner x
  have h1v : 4 * (mat x 0 0 v * mat x 2 2 v) = (mat x 1 1 v + 1) ^ 2 :=
    congrArg (fun z : 𝔸ᶠ[ℤ, ℚ] => z v) h1
  have h2v : 4 * (mat x 0 2 v * mat x 2 0 v) = (mat x 1 1 v - 1) ^ 2 :=
    congrArg (fun z : 𝔸ᶠ[ℤ, ℚ] => z v) h2
  have key : ∀ s a b : v.adicCompletion ℚ, Valued.v a < 1 → Valued.v b < 1 → a * b = s ^ 2 →
      Valued.v s < 1 := fun s a b ha hb hs => by
    rw [← pow_lt_one_iff two_ne_zero, ← map_pow, ← hs, map_mul]
    exact mul_lt_one' ha hb
  have hs := key ((mat x 1 1 v + 1) / 2) _ _ (h 0 0 (by decide) (by decide))
    (h 2 2 (by decide) (by decide)) (by rw [div_pow, ← h1v]; ring)
  have ht := key ((mat x 1 1 v - 1) / 2) _ _ (h 0 2 (by decide) (by decide))
    (h 2 0 (by decide) (by decide)) (by rw [div_pow, ← h2v]; ring)
  have h3 := (Valuation.map_sub Valued.v ((mat x 1 1 v + 1) / 2) ((mat x 1 1 v - 1) / 2)).trans_lt
    (max_lt hs ht)
  rw [show (mat x 1 1 v + 1) / 2 - (mat x 1 1 v - 1) / 2 = 1 by ring, map_one] at h3
  exact lt_irrefl _ h3

open scoped Classical in
/-- The idempotent finite adèle of a set of places. -/
def indicator (T : Set (HeightOneSpectrum ℤ)) : 𝔸ᶠ[ℤ, ℚ] :=
  ⟨fun v => if v ∈ T then 1 else 0, Filter.Eventually.of_forall fun v => by
    show (if v ∈ T then (1 : v.adicCompletion ℚ) else 0) ∈ v.adicCompletionIntegers ℚ
    split_ifs
    · exact one_mem _
    · exact zero_mem _⟩

/-- The indicator is `1` at the places of the set. -/
theorem indicator_of_mem {T : Set (HeightOneSpectrum ℤ)} {v} (h : v ∈ T) : indicator T v = 1 :=
  if_pos h

/-- The indicator is `0` at the other places. -/
theorem indicator_of_notMem {T : Set (HeightOneSpectrum ℤ)} {v} (h : v ∉ T) : indicator T v = 0 :=
  if_neg h

/-- The indicator is an idempotent. -/
theorem indicator_mul_self (T : Set (HeightOneSpectrum ℤ)) :
    indicator T * indicator T = indicator T :=
  FiniteAdeleRing.ext ℚ fun v => by
    change indicator T v * indicator T v = _
    by_cases h : v ∈ T
    · rw [indicator_of_mem h, one_mul]
    · rw [indicator_of_notMem h, zero_mul]

/-- Every element `x` of `PGL₂` over the finite adèles is the class of a matrix. At every place the
determinant of the matrix is, up to sign, a corner entry of `x` that is not in the maximal ideal. -/
theorem exists_adGL_eq (x : soq 𝔸ᶠ[ℤ, ℚ]) : ∃ g : GL (Fin 2) 𝔸ᶠ[ℤ, ℚ], adGL 𝔸ᶠ[ℤ, ℚ] g = x ∧
    ∀ v : HeightOneSpectrum ℤ, ∃ i j : Fin 3, i ≠ 1 ∧ j ≠ 1 ∧ 1 ≤ Valued.v (mat x i j v) ∧
      ((GeneralLinearGroup.det g : 𝔸ᶠ[ℤ, ℚ]) v) ^ 2 = mat x i j v ^ 2 := by
  choose i j hi hj hij using exists_one_le_valued x
  let e := indicator {v | i v = 0}
  let f := indicator {v | j v = 0}
  let τ : 𝔸ᶠ[ℤ, ℚ] := e * f * mat x 0 0 + e * (1 - f) * mat x 0 2 + (1 - e) * f * mat x 2 0 +
    (1 - e) * (1 - f) * mat x 2 2
  have hcase : ∀ k : Fin 3, k ≠ 1 → k = 0 ∨ k = 2 := by decide
  have hind : ∀ (k : HeightOneSpectrum ℤ → Fin 3) v, k v = 2 → indicator {v | k v = 0} v = 0 :=
    fun k v hk => indicator_of_notMem fun h : k v = 0 => absurd (h.symm.trans hk) (by decide)
  have hτ : ∀ v, τ v = mat x (i v) (j v) v := fun v => by
    change e v * f v * mat x 0 0 v + e v * (1 - f v) * mat x 0 2 v + (1 - e v) * f v * mat x 2 0 v +
      (1 - e v) * (1 - f v) * mat x 2 2 v = _
    rcases hcase _ (hi v) with h | h <;> rcases hcase _ (hj v) with h' | h'
    · rw [h, h', show e v = 1 from indicator_of_mem h, show f v = 1 from indicator_of_mem h']
      ring
    · rw [h, h', show e v = 1 from indicator_of_mem h, show f v = 0 from hind j v h']
      ring
    · rw [h, h', show e v = 0 from hind i v h, show f v = 1 from indicator_of_mem h']
      ring
    · rw [h, h', show e v = 0 from hind i v h, show f v = 0 from hind j v h']
      ring
  have hunit : IsUnit τ := FiniteAdeleRing.isUnit_iff.2
    ⟨fun v h => by simpa [← hτ, h] using hij v, τ.2.mono fun v hv => le_antisymm hv
      ((hij v).trans_eq (congrArg Valued.v (hτ v)).symm)⟩
  obtain ⟨g, hg, hdet⟩ := exists_adGL_eq_of_swap x (indicator_mul_self _)
    (indicator_mul_self _) hunit.unit
    hunit.unit_spec.symm
  refine ⟨g, hg, fun v => ⟨i v, j v, hi v, hj v, hij v, ?_⟩⟩
  have hsq : ∀ T, (2 * indicator T - 1) ^ 2 = 1 := fun T => by
    linear_combination 4 * indicator_mul_self T
  have h : (GeneralLinearGroup.det g : 𝔸ᶠ[ℤ, ℚ]) ^ 2 = τ ^ 2 := by
    rw [hdet, mul_pow, mul_pow, hsq, hsq, one_mul, mul_one, hunit.unit_spec]
  rw [← hτ]
  exact congrArg (fun z : 𝔸ᶠ[ℤ, ℚ] => z v) h

/-- Over a field every element of `PGL₂` is the class of a matrix. -/
theorem surjective_adGL_of_field (F : Type) [Field F] [Algebra ℚ F] :
    Function.Surjective (adGL F) := by
  intro x
  have : CharZero F := algebraRat.charZero F
  have h : ∀ e f : F, e * e = e → f * f = f → e * f * mat x 0 0 + e * (1 - f) * mat x 0 2 +
      (1 - e) * f * mat x 2 0 + (1 - e) * (1 - f) * mat x 2 2 ≠ 0 → ∃ g, adGL F g = x :=
    fun e f he hf h0 => (exists_adGL_eq_of_swap x he hf (Units.mk0 _ h0) rfl).imp fun _ hg => hg.1
  by_contra hx
  have h00 : mat x 0 0 = 0 := by
    by_contra h0
    exact hx (h 1 1 (one_mul 1) (one_mul 1) (by simpa using h0))
  have h02 : mat x 0 2 = 0 := by
    by_contra h0
    exact hx (h 1 0 (one_mul 1) (zero_mul 0) (by simpa using h0))
  obtain ⟨h1, h2⟩ := corner_mul_corner x
  rw [h00, zero_mul, mul_zero, eq_comm, sq_eq_zero_iff] at h1
  rw [h02, zero_mul, mul_zero, eq_comm, sq_eq_zero_iff] at h2
  have h3 : (2 : F) = 0 := by linear_combination h1 - h2
  exact two_ne_zero h3

/-- The elements of `PGL₂` over the finite adèles that are classes of matrices with determinant in
`signs`. -/
def signGroup : Subgroup (soq 𝔸ᶠ[ℤ, ℚ]) :=
  (IdeleSigns.signs.comap GeneralLinearGroup.det).map (adGL 𝔸ᶠ[ℤ, ℚ])

/-- The class of a matrix is in `signGroup` exactly when its determinant is in `signs`. -/
theorem adGL_mem_signGroup_iff (g : GL (Fin 2) 𝔸ᶠ[ℤ, ℚ]) :
    adGL 𝔸ᶠ[ℤ, ℚ] g ∈ signGroup ↔ GeneralLinearGroup.det g ∈ IdeleSigns.signs := by
  constructor
  · intro hg
    obtain ⟨g', hg', he⟩ := Subgroup.mem_map.1 hg
    obtain ⟨u, hu⟩ := exists_det_eq_mul_self (g'⁻¹ * g) (by
      rw [map_mul, map_inv, he, inv_mul_cancel])
    have hdet : GeneralLinearGroup.det g = GeneralLinearGroup.det g' * (u * u) := by
      rw [← hu, ← map_mul, mul_inv_cancel_left]
    rw [hdet]
    exact IdeleSigns.signs.mul_mem (Subgroup.mem_comap.1 hg') (IdeleSigns.mul_self_mem_signs u)
  · exact fun h => Subgroup.mem_map.2 ⟨g, Subgroup.mem_comap.2 h, rfl⟩

/-- Rational elements are in `signGroup`. -/
theorem soqMap_mem_signGroup (x : soq ℚ) : soqMap (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]) x ∈ signGroup := by
  obtain ⟨g, rfl⟩ := surjective_adGL_of_field ℚ x
  rw [show soqMap (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]) (adGL ℚ g) =
    adGL 𝔸ᶠ[ℤ, ℚ] (Units.map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]).mapMatrix.toMonoidHom g) from
      soq_ext (adGL_map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]) g).symm, adGL_mem_signGroup_iff]
  convert! IdeleSigns.rational_mem_signs (GeneralLinearGroup.det g)
  exact Units.ext (RingHom.map_det _ _).symm

open scoped commutatorElement in
/-- Commutators are in `signGroup`. -/
theorem commutatorElement_mem_signGroup (x y : soq 𝔸ᶠ[ℤ, ℚ]) : ⁅x, y⁆ ∈ signGroup := by
  obtain ⟨g, rfl, -⟩ := exists_adGL_eq x
  obtain ⟨h, rfl, -⟩ := exists_adGL_eq y
  rw [← map_commutatorElement, adGL_mem_signGroup_iff, map_commutatorElement,
    commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)]
  exact one_mem _

/-- Classes of matrices of determinant one are in `signGroup`. -/
theorem adGL_mem_signGroup_of_det (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[ℤ, ℚ]) :
    adGL 𝔸ᶠ[ℤ, ℚ] (Matrix.SpecialLinearGroup.toGL g) ∈ signGroup := by
  rw [adGL_mem_signGroup_iff, show GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL g) = 1
    from Units.ext g.2]
  exact one_mem _

/-- The integral elements of `PGL₂` that are `1` modulo `5` are in `signGroup`. -/
theorem mem_signGroup_of_valued (x : soq 𝔸ᶠ[ℤ, ℚ])
    (h : ∀ (v : HeightOneSpectrum ℤ) i j, Valued.v (mat x i j v) ≤ 1)
    (h5 : ∀ i j, Valued.v
      (mat x i j IdeleSigns.placeFive - (1 : Matrix (Fin 3) (Fin 3) _) i j) < 1) :
    x ∈ signGroup := by
  obtain ⟨g, rfl, hg⟩ := exists_adGL_eq x
  rw [adGL_mem_signGroup_iff]
  refine IdeleSigns.mem_signs_of_valued _ (fun v => ?_) ?_
  · obtain ⟨i, j, -, -, hij, hdet⟩ := hg v
    have h1 : Valued.v ((GeneralLinearGroup.det g : 𝔸ᶠ[ℤ, ℚ]) v) ^ 2 = 1 := by
      rw [← map_pow, hdet, map_pow, le_antisymm (h v i j) hij, one_pow]
    exact le_antisymm ((pow_le_one_iff two_ne_zero).1 h1.le) ((one_le_pow_iff two_ne_zero).1 h1.ge)
  · obtain ⟨i, j, hi, hj, hij, hdet⟩ := hg IdeleSigns.placeFive
    have hii : i = j := by
      by_contra hne
      have := h5 i j
      rw [Matrix.one_apply_ne hne, sub_zero] at this
      exact absurd hij (not_le.2 this)
    subst hii
    set x := mat (adGL 𝔸ᶠ[ℤ, ℚ] g) i i IdeleSigns.placeFive
    have hx := h5 i i
    rw [Matrix.one_apply_eq] at hx
    have hx1 : Valued.v (x + 1) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (max_le (h _ _ _) (map_one _).le)
    rw [hdet, show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, map_mul]
    exact mul_lt_one_of_lt_of_le hx hx1

/-- Not every element of `PGL₂` over the finite adèles is in `signGroup`. -/
theorem exists_notMem_signGroup : ∃ x : soq 𝔸ᶠ[ℤ, ℚ], x ∉ signGroup :=
  ⟨adGL 𝔸ᶠ[ℤ, ℚ] (dG IdeleSigns.isUnit_twoAtFive.unit), fun h =>
    IdeleSigns.twoAtFive_notMem_signs (by
      rw [adGL_mem_signGroup_iff] at h
      convert! h
      exact Units.ext (by simp [dG, Matrix.det_fin_two_of]))⟩

end Ideles

end ComplementaryLemmas.ProjectiveLinear
