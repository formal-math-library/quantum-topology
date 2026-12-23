/-
Realisations of fusion rules in a linear monoidal category with a dagger: orthonormal
decompositions, squared norms of the basis vectors, and the orthonormal rescaling.
-/
import Canon.Lemmas.FSymbol.Braided
import Canon.Lemmas.FSymbol.Multiplicity
import Canon.Lemmas.TensorCat.Unitary
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic

/-!
# Realisations and daggers

Let `C` be a `ℂ`-linear monoidal category with a dagger and `R` a realisation of
multiplicity-free fusion rules in `C`.

* `FSymbol.Realization.Decomp.IsOrthonormal`: the projections of a decomposition are the
  daggers of its inclusions.  The coefficients of the dagger of a morphism between objects with
  orthonormal decompositions are the conjugates of the transposed coefficients
  (`FSymbol.Realization.Decomp.entry_dagger`), so daggers of corresponding morphisms correspond
  (`FSymbol.Realization.Decomp.Rel.dagger`).
* `FSymbol.Realization.IsOrthonormal`: the dual basis vectors are the daggers of the basis
  vectors.  Then tensor products of orthonormal decompositions are orthonormal
  (`FSymbol.Realization.Decomp.IsOrthonormal.tensor`).
* `FSymbol.Realization.normSq`: the squared norms of the basis vectors.  The unitarity of the
  associator relates them through the F-symbols
  (`FSymbol.Realization.sum_fSymbol_mul_conj_mul_normSq`).
-/

namespace FSymbol

open CategoryTheory MonoidalCategory TensorCat TensorCat.DaggerCategory

universe v u v' u' uS

section Dagger

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization ℂ C N)

namespace Realization

/-- The coefficient of the dagger of an endomorphism is the conjugate of its coefficient. -/
theorem coeff_dagger (s : S) (f : R.X s ⟶ R.X s) :
    R.coeff s (dagger f) = starRingEnd ℂ (R.coeff s f) := by
  conv_lhs => rw [R.eq_coeff_smul s f, dagger_smul, dagger_id, R.coeff_smul_id]

/-- A realisation is orthonormal when its dual basis vectors are the daggers of its basis
vectors. -/
def IsOrthonormal : Prop :=
  ∀ s t u, R.w s t u = dagger (R.v s t u)

/-- The squared norm of the basis vector of a channel: the scalar by which the basis vector
followed by its dagger acts. -/
def normSq (s t u : S) : ℂ :=
  R.coeff u (R.v s t u ≫ dagger (R.v s t u))

/-- A basis vector followed by its dagger is the multiple of the identity by its squared
norm. -/
theorem v_dagger_v (s t u : S) :
    R.v s t u ≫ dagger (R.v s t u) = R.normSq s t u • 𝟙 (R.X u) :=
  R.eq_coeff_smul u _

/-- Basis vectors of different channels are orthogonal for the dagger. -/
theorem v_dagger_v_of_ne (s t : S) {u u' : S} (h : u ≠ u') :
    R.v s t u ≫ dagger (R.v s t u') = 0 :=
  R.hom_eq_zero u u' h _

/-- The squared norm of the basis vector of an inadmissible channel is zero. -/
theorem normSq_eq_zero {s t u : S} (h : ¬N s t u) : R.normSq s t u = 0 := by
  rw [normSq, R.v_eq_zero s t u h, Limits.zero_comp, R.coeff_zero]

/-- The dagger of a basis vector is the multiple of the dual basis vector by the squared
norm. -/
theorem dagger_v (s t u : S) : dagger (R.v s t u) = R.normSq s t u • R.w s t u :=
  R.eq_coeff_smul_w _

/-- An isomorphism onto an object of a realisation followed by its dagger is a multiple of the
identity, by the scalar of the dagger followed by the isomorphism. -/
theorem iso_hom_dagger_hom {Y : C} {e : S} (φ : Y ≅ R.X e) :
    φ.hom ≫ dagger φ.hom = R.coeff e (dagger φ.hom ≫ φ.hom) • 𝟙 Y := by
  have h := R.eq_coeff_smul e (dagger φ.hom ≫ φ.hom)
  have h2 : φ.hom ≫ dagger φ.hom = φ.hom ≫ (dagger φ.hom ≫ φ.hom) ≫ φ.inv := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h2]
  conv_lhs => rw [h]
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]

/-- The squared norms of an orthonormal realisation are one on the admissible channels. -/
theorem IsOrthonormal.normSq_eq_one {R : Realization ℂ C N} (hR : R.IsOrthonormal) {s t u : S}
    (h : N s t u) : R.normSq s t u = 1 := by
  rw [normSq, ← hR, R.v_w s t u h, R.coeff_id]

end Realization

end Dagger

section DecompDagger

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear ℂ C'] [MonoidalCategory C']
  [DaggerCategory C']
  {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  {R : Realization ℂ C N} {R' : Realization ℂ C' N}
  {I J : S → Type uS} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] {Y Z : C} {Y' Z' : C'}

namespace Realization.Decomp

/-- A decomposition is orthonormal when its projections are the daggers of its inclusions. -/
def IsOrthonormal (d : R.Decomp I Y) : Prop :=
  ∀ s i, d.π s i = dagger (d.ι s i)

/-- The dagger of a projection of an orthonormal decomposition is the inclusion. -/
theorem IsOrthonormal.dagger_π {d : R.Decomp I Y} (hd : d.IsOrthonormal) (s : S) (i : I s) :
    dagger (d.π s i) = d.ι s i := by
  rw [hd s i, dagger_dagger]

/-- The coefficients of the dagger of a morphism between objects with orthonormal
decompositions are the conjugates of the transposed coefficients of the morphism. -/
theorem entry_dagger {d : R.Decomp I Y} {e : R.Decomp J Z} (hd : d.IsOrthonormal)
    (he : e.IsOrthonormal) (f : Y ⟶ Z) (s : S) (i : I s) (j : J s) :
    e.entry d (dagger f) s j i = starRingEnd ℂ (d.entry e f s i j) := by
  rw [entry, entry, ← R.coeff_dagger, dagger_comp, dagger_comp, he.dagger_π, ← hd s i,
    Category.assoc]

/-- The daggers of corresponding morphisms between objects with orthonormal decompositions
correspond. -/
theorem Rel.dagger {d : R.Decomp I Y} {e : R.Decomp J Z} {d' : R'.Decomp I Y'}
    {e' : R'.Decomp J Z'} (hd : d.IsOrthonormal) (he : e.IsOrthonormal)
    (hd' : d'.IsOrthonormal) (he' : e'.IsOrthonormal) {f : Y ⟶ Z} {f' : Y' ⟶ Z'}
    (hf : Rel d e d' e' f f') : Rel e d e' d' (dagger f) (dagger f') := by
  intro s j i
  rw [entry_dagger hd he, entry_dagger hd' he', hf s i j]

/-- An isomorphism between objects with orthonormal decompositions that corresponds, together
with its inverse, to an identity is unitary: its dagger is its inverse. -/
theorem Rel.dagger_eq_inv {d : R.Decomp I Y} {e : R.Decomp J Y} {d' : R'.Decomp I Y'}
    {e' : R'.Decomp J Z'} (hd : d.IsOrthonormal) (he : e.IsOrthonormal)
    (hd' : d'.IsOrthonormal) (he' : e'.IsOrthonormal) {φ : Y' ≅ Z'}
    (h : Rel d e d' e' (𝟙 Y) φ.hom) (h' : Rel e d e' d' (𝟙 Y) φ.inv) :
    DaggerCategory.dagger φ.hom = φ.inv := by
  have h1 := h.dagger hd he hd' he'
  rw [dagger_id] at h1
  exact h1.unique h'

/-- An orthonormal decomposition transported along a unitary isomorphism is orthonormal. -/
theorem IsOrthonormal.ofIso [DecidableEq S] {d : R.Decomp I Y} (hd : d.IsOrthonormal)
    {φ : Y ≅ Z} (hφ : DaggerCategory.dagger φ.hom = φ.inv) : (d.ofIso φ).IsOrthonormal := by
  intro s i
  change φ.inv ≫ d.π s i = DaggerCategory.dagger (d.ι s i ≫ φ.hom)
  rw [dagger_comp, hφ, hd]

end Realization.Decomp

/-- The decomposition of an object of a realisation by a single copy of itself is
orthonormal. -/
theorem Realization.single_isOrthonormal [DecidableEq S] (R : Realization ℂ C N) (e : S) :
    (R.single e).IsOrthonormal := by
  intro s x
  obtain ⟨⟨⟩, rfl⟩ := x
  change 𝟙 (R.X s) = dagger (𝟙 (R.X s))
  rw [dagger_id]

/-- The decomposition of the unit object as a single copy of `X e` is orthonormal when the
unit isomorphism is unitary. -/
theorem Realization.unitDecomp_isOrthonormal [DecidableEq S] (R : Realization ℂ C N) {e : S}
    {ε : 𝟙_ C ≅ R.X e} (hε : dagger ε.hom = ε.inv) : (R.unitDecomp e ε).IsOrthonormal :=
  (R.single_isOrthonormal e).ofIso (dagger_inv_of_dagger_hom ε hε)

end DecompDagger

section Unitary

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization ℂ C N)

namespace Realization

omit [MonoidalLinear ℂ C] in
/-- The tensor product of two orthonormal decompositions along an orthonormal realisation is
orthonormal. -/
theorem Decomp.IsOrthonormal.tensor [∀ s t u, Decidable (N s t u)] {R : Realization ℂ C N}
    (hR : R.IsOrthonormal) {I J : S → Type uS} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    {Y Z : C} {d : R.Decomp I Y} {e : R.Decomp J Z} (hd : d.IsOrthonormal)
    (he : e.IsOrthonormal) : (d.tensor e).IsOrthonormal := by
  intro u x
  change (d.π x.1.1.1 x.2.1 ⊗ₘ e.π x.1.1.2 x.2.2) ≫ R.w x.1.1.1 x.1.1.2 u =
    dagger (R.v x.1.1.1 x.1.1.2 u ≫ (d.ι x.1.1.1 x.2.1 ⊗ₘ e.ι x.1.1.2 x.2.2))
  rw [dagger_comp, IsUnitaryFusion.dagger_tensorHom, hR, hd, he]

/-- Left-nested basis vectors of different channels are orthogonal for the dagger, and the
squared norm of a left-nested basis vector is the product of the squared norms. -/
theorem coeff_left_dagger_left [DecidableEq S] (s t u v x x' : S) :
    R.coeff v ((R.v x u v ≫ R.v s t x ▷ R.X u) ≫ dagger (R.v x' u v ≫ R.v s t x' ▷ R.X u)) =
      if x = x' then R.normSq s t x * R.normSq x u v else 0 := by
  rw [dagger_comp, IsUnitaryFusion.dagger_whiskerRight, Category.assoc,
    ← comp_whiskerRight_assoc]
  split_ifs with h
  · subst h
    rw [R.v_dagger_v, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, R.v_dagger_v, smul_smul, R.coeff_smul_id]
  · rw [R.v_dagger_v_of_ne s t h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero,
      R.coeff_zero]

/-- Right-nested basis vectors of different channels are orthogonal for the dagger, and the
squared norm of a right-nested basis vector is the product of the squared norms. -/
theorem coeff_right_dagger_right [DecidableEq S] (s t u v y y' : S) :
    R.coeff v ((R.v s y v ≫ R.X s ◁ R.v t u y) ≫ dagger (R.v s y' v ≫ R.X s ◁ R.v t u y')) =
      if y = y' then R.normSq t u y * R.normSq s y v else 0 := by
  rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  split_ifs with h
  · subst h
    rw [R.v_dagger_v, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, R.v_dagger_v, smul_smul,
      R.coeff_smul_id]
  · rw [R.v_dagger_v_of_ne t u h, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp,
      Limits.comp_zero, R.coeff_zero]

/-- The unitarity of the associator in the bases of a realisation: the rows of a block of
F-symbols are orthogonal for the squared norms of the right-nested basis vectors, with the
squared norms of the left-nested basis vectors as squared lengths. -/
theorem sum_fSymbol_mul_conj_mul_normSq [DecidableEq S] (s t u v x x' : S) :
    ∑ y, R.fSymbol s t u v x y * starRingEnd ℂ (R.fSymbol s t u v x' y) *
        (R.normSq t u y * R.normSq s y v) =
      if x = x' then R.normSq s t x * R.normSq x u v else 0 := by
  rw [← R.coeff_left_dagger_left]
  have h : (R.v x u v ≫ R.v s t x ▷ R.X u) ≫ dagger (R.v x' u v ≫ R.v s t x' ▷ R.X u) =
      (R.v x u v ≫ R.v s t x ▷ R.X u ≫ (α_ (R.X s) (R.X t) (R.X u)).hom) ≫
        dagger (R.v x' u v ≫ R.v s t x' ▷ R.X u ≫ (α_ (R.X s) (R.X t) (R.X u)).hom) := by
    rw [← Category.assoc (R.v x' u v), dagger_comp (R.v x' u v ≫ R.v s t x' ▷ R.X u),
      IsUnitaryFusion.dagger_associator]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [h, R.assoc_hom, R.assoc_hom, map_sum, Preadditive.sum_comp, R.coeff_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Preadditive.comp_sum, R.coeff_sum, Finset.sum_eq_single y]
  · rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, R.coeff_smul, R.coeff_smul,
      R.coeff_right_dagger_right, if_pos rfl]
    ring
  · intro y' _ hy'
    rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, R.coeff_smul, R.coeff_smul,
      R.coeff_right_dagger_right, if_neg (Ne.symm hy'), mul_zero, mul_zero]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- If the blocks of F-symbols of a realisation are unitary matrices, an F-symbol intertwines
the squared norms of the left-nested and of the right-nested basis vectors of its channels. -/
theorem normSq_mul_fSymbol [DecidableEq S] [∀ s t u, Decidable (N s t u)]
    {G : S → S → S → S → S → S → ℂ} (hG : IsInverse N R.fSymbol G)
    (hU : ∀ s t u v x y, G s t u v y x = starRingEnd ℂ (R.fSymbol s t u v x y))
    (s t u v x y : S) :
    R.normSq s t x * R.normSq x u v * R.fSymbol s t u v x y =
      R.fSymbol s t u v x y * (R.normSq t u y * R.normSq s y v) := by
  have h1 : ∑ x', (∑ y', R.fSymbol s t u v x y' * starRingEnd ℂ (R.fSymbol s t u v x' y') *
      (R.normSq t u y' * R.normSq s y' v)) * R.fSymbol s t u v x' y =
      R.normSq s t x * R.normSq x u v * R.fSymbol s t u v x y := by
    rw [Finset.sum_eq_single x]
    · rw [R.sum_fSymbol_mul_conj_mul_normSq, if_pos rfl]
    · intro x' _ hx'
      rw [R.sum_fSymbol_mul_conj_mul_normSq, if_neg (Ne.symm hx'), zero_mul]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have h2 : ∑ x', (∑ y', R.fSymbol s t u v x y' * starRingEnd ℂ (R.fSymbol s t u v x' y') *
      (R.normSq t u y' * R.normSq s y' v)) * R.fSymbol s t u v x' y =
      ∑ y', R.fSymbol s t u v x y' * (R.normSq t u y' * R.normSq s y' v) *
        ∑ x', G s t u v y' x' * R.fSymbol s t u v x' y := by
    simp only [Finset.sum_mul, Finset.mul_sum, hU]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x' _ => ?_
    ring
  rw [← h1, h2, Finset.sum_eq_single y]
  · rw [hG.2]
    by_cases hN : N t u y ∧ N s y v
    · rw [if_pos ⟨rfl, hN⟩, mul_one]
    · have h0 : R.normSq t u y * R.normSq s y v = 0 := by
        by_cases h3 : N t u y
        · rw [R.normSq_eq_zero (fun h4 => hN ⟨h3, h4⟩), mul_zero]
        · rw [R.normSq_eq_zero h3, zero_mul]
      rw [h0, mul_zero, zero_mul]
  · intro y' _ hy'
    rw [hG.2, if_neg (fun h => hy' h.1), mul_zero]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

end Realization

end Unitary

section RescaleBraided

variable {k : Type*} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization k C N)

/-- Rescaling the basis vectors multiplies the R-symbol of a channel of `s ⊗ t` by the ratio of
the scalars of the channels of `s ⊗ t` and of `t ⊗ s`. -/
theorem Realization.rescale_rSymbol (g : S → S → S → kˣ) (s t u : S) :
    (R.rescale g).rSymbol s t u = (g s t u * (g t s u)⁻¹ : kˣ) * R.rSymbol s t u := by
  simp only [Realization.rSymbol, Realization.rescale, Linear.smul_comp, Linear.comp_smul,
    R.coeff_smul, Units.val_mul]
  ring

end RescaleBraided

section Normalize

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization ℂ C N)

/-- The inverse of a non-zero real number as a unit of `ℂ`, and one at zero. -/
noncomputable def realInvUnit (x : ℝ) : ℂˣ :=
  if h : x = 0 then 1 else (Units.mk0 (x : ℂ) (Complex.ofReal_ne_zero.2 h))⁻¹

/-- The value of the inverse of a non-zero real number as a unit of `ℂ`. -/
theorem realInvUnit_val {x : ℝ} (h : x ≠ 0) : ((realInvUnit x : ℂˣ) : ℂ) = ((x⁻¹ : ℝ) : ℂ) := by
  rw [realInvUnit, dif_neg h, Units.val_inv_eq_inv_val, Units.val_mk0, Complex.ofReal_inv]

namespace Realization

/-- The squared norm of the basis vector of an admissible channel is a positive real number,
when the dagger is positive. -/
theorem exists_normSq_eq
    (hpos : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (c : ℂ), f ≠ 0 → f ≫ dagger f = c • 𝟙 X →
      ∃ r : ℝ, 0 < r ∧ c = r) {s t u : S} (h : N s t u) :
    ∃ r : ℝ, 0 < r ∧ R.normSq s t u = r :=
  hpos (R.v s t u) _ (R.v_ne_zero h) (R.v_dagger_v s t u)

/-- The norm of the basis vector of a channel: the square root of the real part of its squared
norm. -/
noncomputable def norm (s t u : S) : ℝ :=
  Real.sqrt (R.normSq s t u).re

/-- The normalising gauge of a realisation: the inverses of the norms of the basis vectors,
and one where the norm vanishes. -/
noncomputable def normGauge (s t u : S) : ℂˣ :=
  realInvUnit (R.norm s t u)

/-- The norm of a basis vector with real squared norm. -/
theorem norm_eq_sqrt {s t u : S} {r : ℝ} (h : R.normSq s t u = r) :
    R.norm s t u = Real.sqrt r := by
  rw [norm, h, Complex.ofReal_re]

/-- The normalising gauge at a basis vector with positive squared norm `r` is `1 / √r`. -/
theorem normGauge_val {s t u : S} {r : ℝ} (hr : 0 < r) (h : R.normSq s t u = r) :
    ((R.normGauge s t u : ℂˣ) : ℂ) = ((Real.sqrt r)⁻¹ : ℝ) := by
  have h0 : R.norm s t u ≠ 0 := by
    rw [R.norm_eq_sqrt h]
    exact (Real.sqrt_pos.2 hr).ne'
  rw [normGauge, realInvUnit_val h0, R.norm_eq_sqrt h]

/-- The inverse of the normalising gauge at a basis vector with positive squared norm `r` is
`√r`. -/
theorem normGauge_inv_val {s t u : S} {r : ℝ} (hr : 0 < r) (h : R.normSq s t u = r) :
    (((R.normGauge s t u)⁻¹ : ℂˣ) : ℂ) = (Real.sqrt r : ℝ) := by
  rw [Units.val_inv_eq_inv_val, R.normGauge_val hr h, Complex.ofReal_inv, inv_inv]

/-- The conjugate of the normalising gauge times the squared norm is the inverse of the
normalising gauge. -/
theorem conj_normGauge_mul_normSq {s t u : S} {r : ℝ} (hr : 0 < r) (h : R.normSq s t u = r) :
    starRingEnd ℂ ((R.normGauge s t u : ℂˣ) : ℂ) * R.normSq s t u =
      (((R.normGauge s t u)⁻¹ : ℂˣ) : ℂ) := by
  rw [R.normGauge_inv_val hr h, R.normGauge_val hr h, Complex.conj_ofReal, h,
    ← Complex.ofReal_mul]
  congr 1
  have h1 := Real.mul_self_sqrt hr.le
  have h0 := (Real.sqrt_pos.2 hr).ne'
  rw [inv_mul_eq_iff_eq_mul₀ h0]
  exact h1.symm

/-- The normalising gauge only depends on the squared norm. -/
theorem normGauge_congr {s t u s' t' u' : S} (h : R.normSq s t u = R.normSq s' t' u') :
    R.normGauge s t u = R.normGauge s' t' u' := by
  rw [normGauge, normGauge, norm, norm, h]

/-- The normalising gauge is multiplicative on pairs of basis vectors with equal products of
squared norms. -/
theorem normGauge_mul_eq {s₁ t₁ u₁ s₂ t₂ u₂ s₃ t₃ u₃ s₄ t₄ u₄ : S} {r₁ r₂ r₃ r₄ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hr₄ : 0 < r₄)
    (h₁ : R.normSq s₁ t₁ u₁ = r₁) (h₂ : R.normSq s₂ t₂ u₂ = r₂)
    (h₃ : R.normSq s₃ t₃ u₃ = r₃) (h₄ : R.normSq s₄ t₄ u₄ = r₄)
    (h : R.normSq s₁ t₁ u₁ * R.normSq s₂ t₂ u₂ = R.normSq s₃ t₃ u₃ * R.normSq s₄ t₄ u₄) :
    R.normGauge s₁ t₁ u₁ * R.normGauge s₂ t₂ u₂ =
      R.normGauge s₃ t₃ u₃ * R.normGauge s₄ t₄ u₄ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, R.normGauge_val hr₁ h₁, R.normGauge_val hr₂ h₂,
    R.normGauge_val hr₃ h₃, R.normGauge_val hr₄ h₄, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hr : r₁ * r₂ = r₃ * r₄ := by
    rw [h₁, h₂, h₃, h₄, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
    exact Complex.ofReal_injective h
  rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul hr₁.le, ← Real.sqrt_mul hr₃.le, hr]

/-- Rescaling a realisation in a category with a positive dagger by its normalising gauge
gives an orthonormal realisation. -/
theorem rescale_normGauge_isOrthonormal
    (hpos : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (c : ℂ), f ≠ 0 → f ≫ dagger f = c • 𝟙 X →
      ∃ r : ℝ, 0 < r ∧ c = r) : (R.rescale R.normGauge).IsOrthonormal := by
  intro s t u
  change (((R.normGauge s t u)⁻¹ : ℂˣ) : ℂ) • R.w s t u =
    dagger (((R.normGauge s t u : ℂˣ) : ℂ) • R.v s t u)
  rw [dagger_smul, R.dagger_v, smul_smul]
  by_cases h : N s t u
  · obtain ⟨r, hr, e⟩ := R.exists_normSq_eq hpos h
    rw [R.conj_normGauge_mul_normSq hr e]
  · rw [R.w_eq_zero s t u h, smul_zero, smul_zero]

end Realization

end Normalize

section NormalizeUnitary

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization ℂ C N)

namespace Realization

/-- If the blocks of F-symbols of a realisation in a unitary fusion category with a positive
dagger are unitary matrices, the normalising gauge does not change the F-symbols. -/
theorem rescale_normGauge_fSymbol [DecidableEq S] [∀ s t u, Decidable (N s t u)]
    (hpos : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (c : ℂ), f ≠ 0 → f ≫ dagger f = c • 𝟙 X →
      ∃ r : ℝ, 0 < r ∧ c = r)
    {G : S → S → S → S → S → S → ℂ} (hG : IsInverse N R.fSymbol G)
    (hU : ∀ s t u v x y, G s t u v y x = starRingEnd ℂ (R.fSymbol s t u v x y)) :
    (R.rescale R.normGauge).fSymbol = R.fSymbol := by
  rw [R.rescale_fSymbol]
  funext s t u v x y
  by_cases h0 : R.fSymbol s t u v x y = 0
  · rw [gauge, h0, mul_zero]
  · obtain ⟨h1, h2, h3, h4⟩ := R.fSymbol_supported s t u v x y h0
    obtain ⟨r₁, hr₁, e₁⟩ := R.exists_normSq_eq hpos h1
    obtain ⟨r₂, hr₂, e₂⟩ := R.exists_normSq_eq hpos h2
    obtain ⟨r₃, hr₃, e₃⟩ := R.exists_normSq_eq hpos h3
    obtain ⟨r₄, hr₄, e₄⟩ := R.exists_normSq_eq hpos h4
    have hn : R.normSq s t x * R.normSq x u v = R.normSq t u y * R.normSq s y v := by
      have h := R.normSq_mul_fSymbol hG hU s t u v x y
      rw [mul_comm (R.fSymbol s t u v x y)] at h
      exact mul_right_cancel₀ h0 h
    have hg := R.normGauge_mul_eq hr₁ hr₂ hr₃ hr₄ e₁ e₂ e₃ e₄ hn
    have h5 : R.normGauge s t x * R.normGauge x u v * (R.normGauge t u y)⁻¹ *
        (R.normGauge s y v)⁻¹ = 1 := by
      rw [hg, mul_assoc, ← mul_inv, mul_inv_cancel]
    rw [gauge, h5, Units.val_one, one_mul]

/-- The squared norm of the basis vector of the channel `s` of `e ⊗ s` in a unital
realisation is the squared norm of the unit isomorphism. -/
theorem IsUnital.normSq_left {R : Realization ℂ C N} {e : S} {ε : 𝟙_ C ≅ R.X e}
    (hu : R.IsUnital e ε) (s : S) :
    R.normSq e s s = R.coeff e (dagger ε.hom ≫ ε.hom) := by
  rw [normSq, hu.v_left, dagger_comp, IsUnitaryFusion.dagger_whiskerRight,
    IsUnitaryFusion.dagger_leftUnitor_inv, Category.assoc, ← comp_whiskerRight_assoc,
    R.iso_hom_dagger_hom ε,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id, R.coeff_smul_id]

/-- The squared norm of the basis vector of the channel `s` of `s ⊗ e` in a unital
realisation is the squared norm of the unit isomorphism. -/
theorem IsUnital.normSq_right {R : Realization ℂ C N} {e : S} {ε : 𝟙_ C ≅ R.X e}
    (hu : R.IsUnital e ε) (s : S) :
    R.normSq s e s = R.coeff e (dagger ε.hom ≫ ε.hom) := by
  rw [normSq, hu.v_right, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_rightUnitor_inv, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, R.iso_hom_dagger_hom ε,
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.inv_hom_id, R.coeff_smul_id]

/-- The unit isomorphism of a unital realisation, rescaled by the normalising gauge. -/
noncomputable def normUnitIso {e : S} (ε : 𝟙_ C ≅ R.X e) : 𝟙_ C ≅ R.X e where
  hom := ((R.normGauge e e e : ℂˣ) : ℂ) • ε.hom
  inv := (((R.normGauge e e e)⁻¹ : ℂˣ) : ℂ) • ε.inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ε.hom_inv_id, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ε.inv_hom_id, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]

/-- A unital realisation rescaled by its normalising gauge is unital for the rescaled unit
isomorphism. -/
theorem IsUnital.rescale_normGauge {R : Realization ℂ C N} {e : S} {ε : 𝟙_ C ≅ R.X e}
    (hu : R.IsUnital e ε) : (R.rescale R.normGauge).IsUnital e (R.normUnitIso ε) where
  fusion_left := hu.fusion_left
  fusion_right := hu.fusion_right
  v_left s := by
    change ((R.normGauge e s s : ℂˣ) : ℂ) • R.v e s s =
      (λ_ (R.X s)).inv ≫ (((R.normGauge e e e : ℂˣ) : ℂ) • ε.hom) ▷ R.X s
    rw [R.normGauge_congr ((hu.normSq_left s).trans (hu.normSq_left e).symm), hu.v_left,
      MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  v_right s := by
    change ((R.normGauge s e s : ℂˣ) : ℂ) • R.v s e s =
      (ρ_ (R.X s)).inv ≫ R.X s ◁ (((R.normGauge e e e : ℂˣ) : ℂ) • ε.hom)
    rw [R.normGauge_congr ((hu.normSq_right s).trans (hu.normSq_left e).symm), hu.v_right,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The rescaled unit isomorphism of a unital realisation in a unitary fusion category with a
positive dagger is unitary. -/
theorem IsUnital.dagger_normUnitIso {R : Realization ℂ C N} {e : S} {ε : 𝟙_ C ≅ R.X e}
    (hu : R.IsUnital e ε)
    (hpos : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (c : ℂ), f ≠ 0 → f ≫ dagger f = c • 𝟙 X →
      ∃ r : ℝ, 0 < r ∧ c = r) :
    dagger (R.normUnitIso ε).hom = (R.normUnitIso ε).inv := by
  change dagger (((R.normGauge e e e : ℂˣ) : ℂ) • ε.hom) =
    (((R.normGauge e e e)⁻¹ : ℂˣ) : ℂ) • ε.inv
  have h1 : dagger ε.hom = R.normSq e e e • ε.inv := by
    rw [hu.normSq_left e]
    have h := R.eq_coeff_smul e (dagger ε.hom ≫ ε.hom)
    have h2 : dagger ε.hom = (dagger ε.hom ≫ ε.hom) ≫ ε.inv := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    conv_lhs => rw [h2, h]
    rw [Linear.smul_comp, Category.id_comp]
  obtain ⟨r, hr, e'⟩ := R.exists_normSq_eq hpos ((hu.fusion_left e e).2 rfl)
  rw [dagger_smul, h1, smul_smul, R.conj_normGauge_mul_normSq hr e']

end Realization

end NormalizeUnitary

section NormalizeBraided

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]
  {S : Type uS} [Fintype S] {N : S → S → S → Prop} (R : Realization ℂ C N)

namespace Realization

/-- The unitarity of the braiding in the bases of a realisation: the squared norms of the
basis vectors of a channel of `s ⊗ t` and of `t ⊗ s` differ by the squared modulus of the
R-symbol. -/
theorem normSq_eq_rSymbol_mul (s t u : S) :
    R.normSq s t u =
      R.rSymbol s t u * starRingEnd ℂ (R.rSymbol s t u) * R.normSq t s u := by
  have h : R.v s t u ≫ dagger (R.v s t u) =
      (R.v s t u ≫ (β_ (R.X s) (R.X t)).hom) ≫
        dagger (R.v s t u ≫ (β_ (R.X s) (R.X t)).hom) := by
    rw [dagger_comp, IsUnitaryBraidedFusion.dagger_braiding, Category.assoc,
      Iso.hom_inv_id_assoc]
  rw [normSq, h, R.v_braiding, dagger_smul, Linear.smul_comp, Linear.comp_smul, R.coeff_smul,
    R.coeff_smul, ← mul_assoc]
  rfl

/-- If the R-symbols of a realisation in a unitary braided fusion category have modulus one
on the admissible channels, the normalising gauge does not change the R-symbols. -/
theorem rescale_normGauge_rSymbol
    (hRU : ∀ s t u, N s t u → R.rSymbol s t u * starRingEnd ℂ (R.rSymbol s t u) = 1) :
    (R.rescale R.normGauge).rSymbol = R.rSymbol := by
  funext s t u
  rw [R.rescale_rSymbol]
  by_cases h : N s t u
  · have hn : R.normSq s t u = R.normSq t s u := by
      rw [R.normSq_eq_rSymbol_mul, hRU s t u h, one_mul]
    rw [R.normGauge_congr hn, mul_inv_cancel, Units.val_one, one_mul]
  · rw [R.rSymbol_eq_zero h, mul_zero]

end Realization

end NormalizeBraided

end FSymbol
