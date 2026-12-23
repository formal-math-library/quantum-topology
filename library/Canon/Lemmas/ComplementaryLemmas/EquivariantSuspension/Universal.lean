import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer
import Canon.Lemmas.ComplementaryLemmas.EquivariantSuspension.Basic

/-!
# Morphisms out of suspension spectra

Morphisms `Σ^∞ Y₊ ⟶ X` of orthogonal `G`-spectra are equivariant maps `Y → X₀`. So the suspension
spectrum of `Y` is unique.

## Main definitions

* `ComplementaryLemmas.EquivariantSuspension.suspensionSpectrum`

## Main results

* `ComplementaryLemmas.EquivariantSuspension.existsUnique_hom`
* `ComplementaryLemmas.EquivariantSuspension.existsUnique_iso`
-/

open CategoryTheory MatrixGroupSpectrum OnePoint OrthogonalGSpectrum Topology

universe u

noncomputable section

namespace ComplementaryLemmas.EquivariantSuspension

section Level

variable (X : OrthogonalSpectrum.{u})

/-- Orthogonal matrices act on the points `x ∧ v`, with `x` of level `0`, through `v`. -/
theorem act_σ_zero (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : X.X 0)
    (v : OnePoint (Fin n → ℝ)) : X.act n A (X.σ 0 n n (zero_add n) x v) =
      X.σ 0 n n (zero_add n) x (OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec v) := by
  have e (i : Fin n) : (finSumFinEquiv.trans (finCongr (zero_add n))).symm i = Sum.inr i := by
    rw [Equiv.symm_apply_eq]
    ext
    simp
  have h := X.σ_equivariant 0 n n (zero_add n) 1 A A (by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e, e, Matrix.fromBlocks_apply₂₂]) x v
  rw [X.act_one] at h
  exact h.symm

/-- A structure map after a structure map from level `0`. -/
theorem σ_σ_zero (n m k : ℕ) (h : n + m = k) (x : X.X 0) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    X.σ n m k h (X.σ 0 n n (zero_add n) x a) b = X.σ 0 k k (zero_add k) x
      (Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) := by
  subst h
  exact X.σ_assoc 0 n m n (n + m) (zero_add n) rfl x a b

end Level

variable {G : Type} [Group G] [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
  (S : SuspensionSpectrum.{u} (G := G) Y) (X : OrthogonalGSpectrum.{u} G)

/-- The points of the level `n` are the base point and the points `y ∧ v`. -/
theorem level_cases {n : ℕ} (x : S.spectrum.obj.V.X n) : x = S.spectrum.obj.V.base n ∨
    ∃ (y : Y) (v : Fin n → ℝ), x = S.spectrum.obj.V.σ 0 n n (zero_add n) (S.unit y) v := by
  obtain ⟨_ | ⟨y, v⟩, h⟩ := (S.level_bijective n).2 x
  exacts [Or.inl h.symm, Or.inr ⟨y, v, h.symm⟩]

variable (f : C(Y, X.obj.V.X 0))

/-- The map `y ∧ v ↦ f y ∧ v` on the level `n`. -/
def descend (n : ℕ) (x : S.spectrum.obj.V.X n) : X.obj.V.X n :=
  ((Equiv.ofBijective _ (S.level_bijective n)).symm x).elim (X.obj.V.base n) fun q =>
    X.obj.V.σ 0 n n (zero_add n) (f q.1) q.2

theorem descend_base (n : ℕ) : descend S X f n (S.spectrum.obj.V.base n) = X.obj.V.base n := by
  have h : (Equiv.ofBijective _ (S.level_bijective n)).symm (S.spectrum.obj.V.base n) = none :=
    (Equiv.symm_apply_eq _).2 rfl
  rw [descend, h]
  rfl

theorem descend_σ (n : ℕ) (y : Y) (v : OnePoint (Fin n → ℝ)) :
    descend S X f n (S.spectrum.obj.V.σ 0 n n (zero_add n) (S.unit y) v) =
      X.obj.V.σ 0 n n (zero_add n) (f y) v := by
  induction v using OnePoint.rec with
  | infty => rw [S.spectrum.obj.V.σ_infty, X.obj.V.σ_infty, descend_base]
  | coe v =>
    have h : (Equiv.ofBijective _ (S.level_bijective n)).symm
        (S.spectrum.obj.V.σ 0 n n (zero_add n) (S.unit y) v) = Option.some (y, v) :=
      (Equiv.symm_apply_eq _).2 rfl
    rw [descend, h]
    rfl

theorem continuous_descend (n : ℕ) : Continuous (descend S X f n) := by
  refine (S.level_quotient n).continuous_iff.2 ?_
  refine (Homeomorph.prodSumDistrib (X := OnePoint (Fin n → ℝ)) (Y := Y)
    (Z := Unit)).symm.isQuotientMap.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, ?_⟩)
  · refine ((X.obj.V.continuous_σ 0 n n (zero_add n)).comp
      ((f.continuous.comp continuous_snd).prodMk continuous_fst)).congr fun q => ?_
    exact (descend_σ S X f n q.2 q.1).symm
  · exact continuous_const.congr fun q => (descend_base S X f n).symm

/-- A continuous map `Y → X₀` gives a morphism `Σ^∞ Y₊ ⟶ X` of orthogonal spectra. -/
def descendHom : S.spectrum.obj.V ⟶ X.obj.V where
  f := descend S X f
  continuous_f := continuous_descend S X f
  f_base := descend_base S X f
  f_act n A x := by
    rcases level_cases S x with rfl | ⟨y, v, rfl⟩
    · rw [S.spectrum.obj.V.act_base, descend_base, X.obj.V.act_base]
    · rw [act_σ_zero, descend_σ, descend_σ, act_σ_zero]
  f_σ n m k h x v := by
    induction v using OnePoint.rec with
    | infty => rw [S.spectrum.obj.V.σ_infty, X.obj.V.σ_infty, descend_base]
    | coe v =>
      rcases level_cases S x with rfl | ⟨y, w, rfl⟩
      · rw [S.spectrum.obj.V.σ_base, descend_base, descend_base, X.obj.V.σ_base]
      · rw [σ_σ_zero, descend_σ, descend_σ, σ_σ_zero]

/-- A continuous equivariant map `Y → X₀` gives one morphism `Σ^∞ Y₊ ⟶ X`. -/
theorem existsUnique_hom (hf : ∀ (g : G) (y : Y), (X.obj.ρ g).f 0 (f y) = f (g • y)) :
    ∃! φ : S.spectrum ⟶ X, ∀ y, φ.hom.hom.f 0 (S.unit y) = f y := by
  have hσ (Z : OrthogonalGSpectrum.{u} G) (z : Z.obj.V.X 0) :
      Z.obj.V.σ 0 0 0 (zero_add 0) z ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = z :=
    Z.obj.V.σ_zero 0 z
  refine ⟨ObjectProperty.homMk ⟨descendHom S X f, fun g => hom_ext_of_f_eq (funext fun n =>
    funext fun x => ?_)⟩, fun y => ?_, fun φ hφ => hom_ext_levels fun n x => ?_⟩
  · change descend S X f n ((S.spectrum.obj.ρ g).f n x) = (X.obj.ρ g).f n (descend S X f n x)
    rcases level_cases S x with rfl | ⟨y, v, rfl⟩
    · rw [(S.spectrum.obj.ρ g).f_base, descend_base, (X.obj.ρ g).f_base]
    · rw [(S.spectrum.obj.ρ g).f_σ, S.unit_smul, descend_σ, descend_σ, (X.obj.ρ g).f_σ, hf]
  · change descend S X f 0 (S.unit y) = f y
    rw [← hσ S.spectrum (S.unit y), descend_σ, hσ]
  · change φ.hom.hom.f n x = descend S X f n x
    rcases level_cases S x with rfl | ⟨y, v, rfl⟩
    · rw [φ.hom.hom.f_base, descend_base]
    · rw [φ.hom.hom.f_σ, hφ, descend_σ]

/-- Two suspension spectra of `Y` are isomorphic by one isomorphism over `Y`. -/
theorem existsUnique_iso (T : SuspensionSpectrum.{u} (G := G) Y) :
    ∃! e : S.spectrum ≅ T.spectrum, ∀ y, e.hom.hom.hom.f 0 (S.unit y) = T.unit y := by
  obtain ⟨φ, hφ, hφ'⟩ := existsUnique_hom S T.spectrum T.unit T.unit_smul
  obtain ⟨ψ, hψ, -⟩ := existsUnique_hom T S.spectrum S.unit S.unit_smul
  have key (Z : SuspensionSpectrum.{u} (G := G) Y) (χ : Z.spectrum ⟶ Z.spectrum)
      (h : ∀ y, χ.hom.hom.f 0 (Z.unit y) = Z.unit y) : χ = 𝟙 _ :=
    (existsUnique_hom Z Z.spectrum Z.unit Z.unit_smul).unique h fun _ => rfl
  exact ⟨⟨φ, ψ, key S _ fun y => (congrArg _ (hφ y)).trans (hψ y),
    key T _ fun y => (congrArg _ (hψ y)).trans (hφ y)⟩, hφ, fun e he => Iso.ext (hφ' _ he)⟩

/-- The suspension spectrum of a `G`-space, for a locally compact group `G`. -/
def suspensionSpectrum (G Y : Type) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    SuspensionSpectrum.{0} (G := G) Y where
  spectrum := spectrum G Y
  unit := unit G Y
  unit_smul := smul_unit
  level_bijective n := by
    have h := (OrthogonalSmash.bijective_point (A := Y) n).comp
      (Equiv.optionCongr (Equiv.prodComm Y (Fin n → ℝ))).bijective
    refine (congrArg Function.Bijective (funext fun q => ?_)).mpr h
    rcases q with _ | ⟨y, v⟩
    exacts [rfl, σ_unit n y v]
  level_quotient n := by
    refine (congrArg IsQuotientMap (funext fun q => ?_)).mpr
      (OrthogonalSmash.isQuotientMap_point (A := Y) n)
    obtain ⟨v, y | y⟩ := q
    exacts [σ_unit n y v, rfl]

end ComplementaryLemmas.EquivariantSuspension
