import Canon.Lemmas.ComplementaryLemmas.CurveExtensions.Products
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.LanglandsStatement.Whittaker.LogDifferential

/-!
# Forms with coefficients on a curve

Let `C` be a smooth projective curve over an algebraically closed field of characteristic zero and
let `T` be an affine scheme over the field. A form with coefficients in the functions on `T`, on the
overlap of the complement of a point with a neighbourhood, is a difference of forms with
coefficients on the two opens up to a multiple `r dt / t`, where `t` is a coordinate at the point.
The coefficient `r` is determined by the class of the form.

## Main results

* `ComplementaryLemmas.CurveExtensions.exists_sub_add_smul`
* `ComplementaryLemmas.CurveExtensions.eq_of_haveSameClass`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon ClassicalLanglands
open AlgebraicGeometry.Scheme.Modules
open LanglandsStatement (IsLogDifferential IsCechTrace)

namespace ComplementaryLemmas.CurveExtensions

variable {k : Type u} [Field k] {C T : Over (Spec (CommRingCat.of k))}

/-- A sum of pulled back sections with coefficients, if multiples of one section are taken out. -/
theorem sum_smul_eq_add [IsAffine T.left] {M : C.left.Modules} [M.IsQuasicoherent]
    {W : C.left.Opens} (hW : IsAffineOpen W) {q : ℕ} (a : Fin q → Γ(T.left, ⊤)) (b : Fin q → k)
    {c : Γ(M, W)} {m d : Fin q → Γ(M, W)} (h : ∀ j, d j = m j - numbersOn C W (b j) • c) :
    ∑ j, constantsOn C T W (a j) • pullbackSec (pullback.fst C.hom T.hom) M W (m j) =
      ∑ j, constantsOn C T W (a j) • pullbackSec (pullback.fst C.hom T.hom) M W (d j) +
        constantsOn C T W (∑ j, numbersOn T ⊤ (b j) * a j) •
          pullbackSec (pullback.fst C.hom T.hom) M W c := by
  have h₁ : constantsOn C T W (∑ j, numbersOn T ⊤ (b j) * a j) •
      pullbackSec (pullback.fst C.hom T.hom) M W c = ∑ j, constantsOn C T W (a j) •
        pullbackSec (pullback.fst C.hom T.hom) M W (numbersOn C W (b j) • c) := by
    refine (congrArg (· • _) (map_sum (constantsOn C T W) _ _)).trans
      ((Finset.sum_smul ..).trans (Finset.sum_congr rfl fun j _ ↦ ?_))
    rw [map_mul, mul_comm, mul_smul, constantsOn_numbersOn_smul hW]
  rw [h₁, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_add, ← map_add, h, sub_add_cancel]

variable [IsSmoothProjectiveCurve C.hom]

variable (C) in
/-- The canonical bundle of a curve is a line bundle. -/
theorem isInvertible_canonicalBundle : (Scheme.canonicalBundle C.hom).IsInvertible :=
  have := CurveBridge.isIntegral C.hom
  isInvertible_of_frames (CurveBridge.hasLineFrames_canonicalBundle C.hom)

variable (C) in
/-- The powers of the canonical bundle are line bundles. -/
theorem isInvertible_tensorPower (b : ℕ) :
    (tensorPower (Scheme.canonicalBundle C.hom) b).IsInvertible := by
  induction b with
  | zero => exact isInvertible_unit C.left
  | succ b ih => exact ih.tensorObj (isInvertible_canonicalBundle C)

variable [IsAlgClosed k] [IsAffine T.left] [CharZero k] {x x' : C.left} {U V U' V' : C.left.Opens}
  {c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)} {c' : Γ(Scheme.canonicalBundle C.hom, U' ⊓ V')}

/-- **Forms with coefficients on the overlap** of the complement of a point and a neighbourhood are
differences of forms with coefficients on the two opens, up to a multiple of `dt / t`. -/
theorem exists_sub_add_smul (hx : IsLogDifferential x U V c) (hV : IsAffineOpen V)
    (n : Γ(family.const C.hom T (Scheme.canonicalBundle C.hom),
      pullback.fst C.hom T.hom ⁻¹ᵁ (U ⊓ V))) :
    ∃ (r : Γ(T.left, ⊤))
      (p : Γ(family.const C.hom T (Scheme.canonicalBundle C.hom), pullback.fst C.hom T.hom ⁻¹ᵁ U))
      (p' : Γ(family.const C.hom T (Scheme.canonicalBundle C.hom), pullback.fst C.hom T.hom ⁻¹ᵁ V)),
      n = sectionRes _ ((pullback.fst C.hom T.hom).preimage_mono inf_le_left) p -
        sectionRes _ ((pullback.fst C.hom T.hom).preimage_mono inf_le_right) p' +
          constantsOn C T (U ⊓ V) r • pullbackSec (pullback.fst C.hom T.hom) _ (U ⊓ V) c := by
  have := (isInvertible_canonicalBundle C).isQuasicoherent
  have : C.left.IsSeparated := isSeparated_of_spec C.hom
  have hUV : IsAffineOpen (U ⊓ V) := hx.isAffineOpen.inf hV
  obtain ⟨t, ht, htc⟩ := hx.exists_isCechTrace hV
  obtain ⟨q, a, ω, rfl⟩ := exists_sum_smul_pullbackSec hUV n
  have hω (j : Fin q) : t (ω j - numbersOn C (U ⊓ V) (t (ω j)) • c) = 0 := by
    refine (eq_sub_of_add_eq ((ht.map_add _ _).symm.trans (congrArg t (sub_add_cancel _ _)))).trans
      (sub_eq_zero.2 ?_)
    exact ((ht.map_smul _ _).trans (by rw [htc, mul_one])).symm
  choose p p' hp using fun j ↦ (ht.eq_zero_iff _).1 (hω j)
  refine ⟨∑ j, numbersOn T ⊤ (t (ω j)) * a j,
    ∑ j, constantsOn C T U (a j) • pullbackSec (pullback.fst C.hom T.hom) _ U (p j),
    ∑ j, constantsOn C T V (a j) • pullbackSec (pullback.fst C.hom T.hom) _ V (p' j), ?_⟩
  refine (sum_smul_eq_add hUV a _ hp).trans (congrArg (· + _) ?_)
  refine Eq.trans ?_ (congrArg₂ (· - ·) (sectionRes_sum_smul inf_le_left a p).symm
    (sectionRes_sum_smul inf_le_right a p').symm)
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Finset.sum_sub_distrib ..)
  rw [map_sub, smul_sub]

/-- **The coefficient of `dt / t` is determined by the class** of the form with coefficients, for
all points of the curve together. -/
theorem eq_of_haveSameClass (hx : IsLogDifferential x U V c) (hV : IsAffineOpen V)
    (hx' : IsLogDifferential x' U' V' c') (hV' : IsAffineOpen V') {r r' : Γ(T.left, ⊤)}
    (h : HaveSameClass (L := family.const C.hom T (Scheme.canonicalBundle C.hom))
      (U₀ := pullback.fst C.hom T.hom ⁻¹ᵁ U) (U₁ := pullback.fst C.hom T.hom ⁻¹ᵁ V)
      (V₀ := pullback.fst C.hom T.hom ⁻¹ᵁ U') (V₁ := pullback.fst C.hom T.hom ⁻¹ᵁ V')
      (constantsOn C T (U ⊓ V) r • pullbackSec (pullback.fst C.hom T.hom) _ (U ⊓ V) c)
      (constantsOn C T (U' ⊓ V') r' • pullbackSec (pullback.fst C.hom T.hom) _ (U' ⊓ V') c')) :
    r = r' := by
  have := (isInvertible_canonicalBundle C).isQuasicoherent
  have : C.left.IsSeparated := isSeparated_of_spec C.hom
  have hU := hx.isAffineOpen
  have hU' := hx'.isAffineOpen
  let _ : Algebra k Γ(T.left, ⊤) := (numbersOn T ⊤).toAlgebra
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k (r - r')).1 fun l ↦ ?_)
  obtain ⟨f, hf, hres⟩ := exists_functionals (T := T) (Scheme.canonicalBundle C.hom)
    l.toAddMonoidHom fun b a ↦ l.map_smul b a
  obtain ⟨t, ht, htc⟩ := hx.exists_isCechTrace hV
  obtain ⟨t', ht', hl⟩ := ht.exists_forall_eq hU' hV' hx'.sup_eq_top
  have htc' := hx.trace_eq hx' ht ht' hl
  obtain ⟨p₀, p₁, q₀, q₁, h₁, h₂, h₃, h₄⟩ := h
  have key {A B D S : C.left.Opens} (hA : IsAffineOpen A) (hB : IsAffineOpen B)
      (hD : IsAffineOpen D) (hS : IsAffineOpen S) (a : S ≤ A) (b : S ≤ B) (d : S ≤ D)
      {p : Γ(family.const C.hom T (Scheme.canonicalBundle C.hom), pullback.fst C.hom T.hom ⁻¹ᵁ A)}
      {q : Γ(family.const C.hom T (Scheme.canonicalBundle C.hom), pullback.fst C.hom T.hom ⁻¹ᵁ B)}
      {s : Γ(T.left, ⊤)} {m : Γ(Scheme.canonicalBundle C.hom, D)}
      (e : sectionRes _ ((pullback.fst C.hom T.hom).preimage_mono a) p -
        sectionRes _ ((pullback.fst C.hom T.hom).preimage_mono b) q =
          sectionRes _ ((pullback.fst C.hom T.hom).preimage_mono d)
            (constantsOn C T D s • pullbackSec (pullback.fst C.hom T.hom) _ D m)) :
      sectionRes _ a (f ⟨A, hA⟩ p) - sectionRes _ b (f ⟨B, hB⟩ q) =
        sectionRes _ d (numbersOn C D (l s) • m) := by
    have := congrArg (f ⟨S, hS⟩) e
    rw [map_sub] at this
    refine Eq.trans (congrArg₂ (· - ·) (hres ⟨A, hA⟩ ⟨S, hS⟩ a p) (hres ⟨B, hB⟩ ⟨S, hS⟩ b q)) ?_
    refine this.trans ((hres ⟨D, hD⟩ ⟨S, hS⟩ d _).symm.trans ?_)
    exact congrArg _ (hf ⟨D, hD⟩ s m)
  have h : HaveSameClass (numbersOn C (U ⊓ V) (l r) • c) (numbersOn C (U' ⊓ V') (l r') • c') :=
    ⟨f ⟨U' ⊓ U, hU'.inf hU⟩ p₀, f ⟨U' ⊓ V, hU'.inf hV⟩ p₁, f ⟨V' ⊓ U, hV'.inf hU⟩ q₀,
      f ⟨V' ⊓ V, hV'.inf hV⟩ q₁,
      key _ _ (hU.inf hV) (hU'.inf (hU.inf hV)) _ _ _ h₁,
      key _ _ (hU.inf hV) (hV'.inf (hU.inf hV)) _ _ _ h₂,
      key _ _ (hU'.inf hV') ((hU'.inf hV').inf hU) _ _ _ h₃,
      key _ _ (hU'.inf hV') ((hU'.inf hV').inf hV) _ _ _ h₄⟩
  have e := hl _ _ h
  have e₁ : t (numbersOn C (U ⊓ V) (l r) • c) = l r :=
    (ht.map_smul _ _).trans (by rw [htc, mul_one])
  have e₂ : t' (numbersOn C (U' ⊓ V') (l r') • c') = l r' :=
    (ht'.map_smul _ _).trans (by rw [htc', htc, mul_one])
  rw [map_sub, ← e₁, ← e₂, e, sub_self]

end ComplementaryLemmas.CurveExtensions

end
