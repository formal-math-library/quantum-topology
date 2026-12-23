import Canon.AlgebraicGeometry.Shimura.Datum.Weight
import Canon.NT.Witnesses.AlgebraicGeometry.Shimura.Datum.Adelic
import Mathlib.NumberTheory.Real.Irrational

noncomputable section

open CategoryTheory IsDedekindDomain TensorProduct

local notation "𝔸f" => CommAlgCat.of ℚ (FiniteAdeleRing ℤ ℚ)

namespace ShimuraDatum.WeightSanity

open ShimuraDatum AlgebraicGroup ShimuraDatum.ConnectedDatumSanity
  ShimuraDatum.ConnectedDatumSanity.GL2Model NT.Witnesses.AlgebraicGeometry.Shimura.Datum.Adelic

/-- `lid` commutes with base change along an algebra map. -/
theorem lid_map {R A B : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (y : R ⊗[R] A) :
    Algebra.TensorProduct.lid R B (Algebra.TensorProduct.map (AlgHom.id R R) f y) =
      f (Algebra.TensorProduct.lid R A y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r a => simp [Algebra.TensorProduct.lid_tmul, map_smul]
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]

/-- `2` is not the square of a rational number. -/
theorem not_exists_rat_mul_self_eq_two : ¬ ∃ x : ℚ, x * x = 2 := by
  rintro ⟨x, hx⟩
  have h : (x : ℝ) * x = 2 := by exact_mod_cast hx
  apply irrational_sqrt_two
  refine ⟨|x|, ?_⟩
  rw [← h, Real.sqrt_mul_self_eq_abs, Rat.cast_abs]

/-- The integral adèles `Ẑ = ∏_v ℤ_v ⊆ 𝔸_f`. -/
def zhatSet : Set (FiniteAdeleRing ℤ ℚ) :=
  {x | ∀ v : HeightOneSpectrum ℤ, x v ∈ v.adicCompletionIntegers ℚ}

theorem isOpen_zhatSet : IsOpen zhatSet :=
  RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_valuationSubring (v.adicCompletion ℚ)

/-- A rational number lying in `Ẑ` is an integer. -/
theorem exists_int_of_algebraMap_mem {t : ℚ} (h : algebraMap ℚ (FiniteAdeleRing ℤ ℚ) t ∈ zhatSet) :
    ∃ n : ℤ, (n : ℚ) = t := by
  obtain ⟨n, hn⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := ℤ) (K := ℚ) t
    fun v => by
      have hv : Valued.v (algebraMap ℚ (v.adicCompletion ℚ) t) ≤ 1 := h v
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hv
      simpa using hv
  exact ⟨n, by simpa using hn⟩

/-- `N(1 ⊗ a) = a²`. -/
theorem normTensor_one_tmul (A : Type) [CommRing A] [Algebra ℝ A] (a : A) :
    normTensor A ((1 : ℂ) ⊗ₜ[ℝ] a) = a * a := by
  simp [normTensor, conjTensor, reTensor_one_tmul]

/-- `2 ∈ ℝˣ`. -/
def twoR : ℝˣ := Units.mk0 2 two_ne_zero

/-- `2 ∈ ℚˣ`. -/
def twoQ : ℚˣ := Units.mk0 2 two_ne_zero

/-- `μ₀ : 𝔾_m → 𝔾_m` over `ℚ`, `a ↦ a⁻²`. -/
def invSq : AlgebraicTorus.weilRestrictionGm (F := ℚ) ℚ ⋙ forget₂ CommGrpCat GrpCat ⟶
    torusG ℚ 1 where
  app A := GrpCat.ofHom ((Pi.constMonoidHom (Fin 1) Aˣ).comp ((invMonoidHom.comp
    (powMonoidHom 2)).comp (Units.map (Algebra.TensorProduct.lid ℚ A).toMonoidHom)))
  naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun u => funext fun _ => by
    have e : Units.map (Algebra.TensorProduct.lid ℚ B).toMonoidHom
        (Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) f.hom : ℚ ⊗[ℚ] A →* ℚ ⊗[ℚ] B) u) =
        Units.map (f.hom : A →* B) (Units.map (Algebra.TensorProduct.lid ℚ A).toMonoidHom u) :=
      Units.ext (lid_map f.hom (Units.val (α := ℚ ⊗[ℚ] A) u))
    change (Units.map (Algebra.TensorProduct.lid ℚ B).toMonoidHom
        (Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) f.hom : ℚ ⊗[ℚ] A →* ℚ ⊗[ℚ] B) u)
          ^ 2)⁻¹ =
      Units.map (f.hom : A →* B) ((Units.map (Algebra.TensorProduct.lid ℚ A).toMonoidHom u ^ 2)⁻¹)
    rw [e, map_inv, map_pow])

/-- The subgroup `{a ∈ Aˣ | a = 1 ∨ 2 is a square in A}` (`⊥` or `⊤`). -/
def sqrtTwoUnits (A : Type) [CommRing A] : Subgroup Aˣ where
  carrier := {a | a = 1 ∨ ∃ x : A, x * x = 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · exact Or.inl (one_mul 1)
    · exact Or.inr hb
    · exact Or.inr ha
    · exact Or.inr ha
  inv_mem' := by
    rintro a (rfl | ha)
    · exact Or.inl inv_one
    · exact Or.inr ha

/-- The test group functor `A ↦ sqrtTwoUnits A` over `ℚ` (not affine). -/
def sqrtTwoGroup : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (sqrtTwoUnits A)
  map {A B} f := GrpCat.ofHom (((Units.map (f.hom : A →* B)).comp
    (sqrtTwoUnits A).subtype).codRestrict (sqrtTwoUnits B) fun a => by
      rcases a.2 with h | ⟨x, hx⟩
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨f.hom x, by rw [← map_mul, hx, map_ofNat]⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The real cocharacter `a ↦ a` of `sqrtTwoGroup_ℝ` (`2` is a square in every `ℝ`-algebra). -/
def sqrtTwoCochar : AlgebraicTorus.weilRestrictionGm (F := ℝ) ℝ ⋙ forget₂ CommGrpCat GrpCat ⟶
    restrictScalarsReal ⋙ sqrtTwoGroup where
  app A := GrpCat.ofHom ((Units.map (Algebra.TensorProduct.lid ℝ A).toMonoidHom).codRestrict
    (sqrtTwoUnits (restrictScalarsReal.obj A)) fun _ => Or.inr ⟨algebraMap ℝ A (Real.sqrt 2), by
      show algebraMap ℝ A (Real.sqrt 2) * algebraMap ℝ A (Real.sqrt 2) = (2 : A)
      rw [← map_mul, Real.mul_self_sqrt zero_le_two, map_ofNat]⟩)
  naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun x =>
    Subtype.ext (Units.ext (lid_map f.hom (Units.val (α := ℝ ⊗[ℝ] A) x))))

/-- Non-instance: the cocharacter `a ↦ a` of the test group is not defined over `ℚ`; a `μ₀` over
`ℚ` would send `2 ∈ ℚˣ` into the trivial group of `ℚ`-points, while `μ(2) = 2 ≠ 1`.
Catalogue: nt-def-shimura-datum-axiom-sv4-rational-weight. -/
theorem not_isDefinedOverRat_sqrtTwoCochar : ¬ IsDefinedOverRat sqrtTwoCochar := by
  rintro ⟨μ₀, h⟩
  have h2 := h (CommAlgCat.of ℝ ℝ) twoR
  let ι : CommAlgCat.of ℚ ℚ ⟶ restrictScalarsReal.obj (CommAlgCat.of ℝ ℝ) :=
    CommAlgCat.ofHom (Algebra.ofId ℚ _)
  let y : (AlgebraicTorus.weilRestrictionGm (F := ℚ) ℚ ⋙ forget₂ CommGrpCat GrpCat).obj
      (CommAlgCat.of ℚ ℚ) := Units.map (Algebra.TensorProduct.lid ℚ ℚ).symm.toMonoidHom twoQ
  have hy : ((AlgebraicTorus.weilRestrictionGm (F := ℚ) ℚ ⋙ forget₂ CommGrpCat GrpCat).map
      ι).hom y = Units.map (Algebra.TensorProduct.lid ℚ
        (restrictScalarsReal.obj (CommAlgCat.of ℝ ℝ))).symm.toMonoidHom twoR := by
    apply Units.ext
    change Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
        (Algebra.ofId ℚ (restrictScalarsReal.obj (CommAlgCat.of ℝ ℝ))) ((1 : ℚ) ⊗ₜ[ℚ] (2 : ℚ)) =
      (1 : ℚ) ⊗ₜ[ℚ] (2 : restrictScalarsReal.obj (CommAlgCat.of ℝ ℝ))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_ofNat]
  have hn := congrArg (fun φ => GrpCat.Hom.hom φ y) (μ₀.naturality ι)
  simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at hn
  have h1 : (μ₀.app (CommAlgCat.of ℚ ℚ)).hom y = 1 := by
    rcases (show sqrtTwoUnits ℚ from (μ₀.app (CommAlgCat.of ℚ ℚ)).hom y).2 with e | e
    · exact Subtype.ext e
    · exact (not_exists_rat_mul_self_eq_two e).elim
  rw [← hy, hn, h1, map_one] at h2
  have h3 : (1 : ℝ) = Algebra.TensorProduct.lid ℝ ℝ ((Algebra.TensorProduct.lid ℝ ℝ).symm 2) :=
    congrArg (fun z : sqrtTwoGroup.obj (restrictScalarsReal.obj (CommAlgCat.of ℝ ℝ)) =>
      Units.val (α := ℝ) (Subtype.val (p := fun u => u ∈ sqrtTwoUnits ℝ) z)) h2
  rw [AlgEquiv.apply_symm_apply] at h3
  norm_num at h3

/-- Test (real points): for `GL₂`, `ν = det`, `T(ℝ)† = det(ℝˣ · 1) = ℝ_{>0}`.
Catalogue: nt-def-t-r-and-t-q-for-a-shimura-datum. -/
theorem mem_realDagger_detNat_iff (t : ℝˣ) :
    (show (gmQ ⋙ forget₂ CommGrpCat GrpCat).obj (.of ℚ ℝ) from t) ∈ realDagger detNat ↔
      0 < (t : ℝ) := by
  unfold realDagger
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨g, hg, hgt⟩
    obtain ⟨hb, hc, hd⟩ := (mem_center_GL2_iff (.of ℚ ℝ) g).1 hg
    let M : Matrix (Fin 2) (Fin 2) ℝ := Units.val (α := Matrix (Fin 2) (Fin 2) ℝ) g
    have hb' : M 0 1 = 0 := hb
    have hc' : M 1 0 = 0 := hc
    have hd' : M 0 0 = M 1 1 := hd
    have e : M.det = (t : ℝ) := congrArg (fun x : ℝˣ => (x : ℝ)) hgt
    rw [Matrix.det_fin_two, hb', hc', ← hd', mul_zero, sub_zero] at e
    have hne : M 0 0 ≠ 0 := fun h0 => t.ne_zero (by rw [← e, h0, mul_zero])
    rw [← e]
    exact mul_self_pos.2 hne
  · intro ht
    let s : ℝˣ := Units.mk0 (Real.sqrt t) (Real.sqrt_ne_zero'.2 ht)
    let g : GL (Fin 2) ℝ := Units.map (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ)).toMonoidHom s
    refine ⟨g, (mem_center_GL2_iff (.of ℚ ℝ) g).2 ⟨?_, ?_, ?_⟩, ?_⟩
    · show (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)) 0 1 = 0
      simp [Matrix.algebraMap_matrix_apply]
    · show (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)) 1 0 = 0
      simp [Matrix.algebraMap_matrix_apply]
    · show (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)) 0 0 =
        (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)) 1 1
      simp [Matrix.algebraMap_matrix_apply]
    · apply Units.ext
      change Matrix.det (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)) = (t : ℝ)
      simp [s, Matrix.det_fin_two, Matrix.algebraMap_matrix_apply, Real.mul_self_sqrt ht.le]

/-- For `GL₂`, `ν = det`, `T(ℚ)† = T(ℚ)⁺ = ℚ_{>0}`; e.g. `2 ∈ T(ℚ)†`
though `2` is not in the image `det(Z(ℚ)) = (ℚˣ)²`, and `-1 ∉ T(ℚ)†` though `-1 ∈ det(G(ℚ))`.
Catalogue: nt-def-t-r-and-t-q-for-a-shimura-datum. -/
theorem mem_ratDagger_detNat_iff (q : ℚˣ) :
    (show (gmQ ⋙ forget₂ CommGrpCat GrpCat).obj (.of ℚ ℚ) from q) ∈ ratDagger detNat ↔
      0 < (q : ℚ) := by
  unfold ratDagger
  rw [Subgroup.mem_comap]
  refine (mem_realDagger_detNat_iff _).trans ?_
  change (0 : ℝ) < algebraMap ℚ ℝ (q : ℚ) ↔ _
  rw [eq_ratCast, Rat.cast_pos]

/-- Degenerate case (`G = T = 𝔾_m`, `ν = id`, so `Z = G`): `T(ℝ)† = T(ℝ)`, e.g. `-1 ∈ T(ℝ)†`
though `-1 ∉ T(ℝ)⁺`.
Catalogue: nt-def-t-r-and-t-q-for-a-shimura-datum. -/
theorem realDagger_id_gmQ : realDagger (𝟙 (gmQ ⋙ forget₂ CommGrpCat GrpCat)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  unfold realDagger
  rw [(gmDiagram_derivedGroup_eq_bot_center_eq_top _).2]
  exact ⟨x, Subgroup.mem_top x, rfl⟩

/-- Degenerate case (`G = T = 𝔾_m`, `ν = id`): `T(ℚ)† = T(ℚ)`.
Catalogue: nt-def-t-r-and-t-q-for-a-shimura-datum. -/
theorem ratDagger_id_gmQ : ratDagger (𝟙 (gmQ ⋙ forget₂ CommGrpCat GrpCat)) = ⊤ := by
  unfold ratDagger
  rw [realDagger_id_gmQ, Subgroup.comap_top]

end ShimuraDatum.WeightSanity
