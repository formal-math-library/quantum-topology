import Canon.AlgebraicGeometry.FarguesFontaine.CoverFunctions
import Canon.NumberTheory.Motive.SemisimpleIsocrystal
import Mathlib.RingTheory.WittVector.Teichmuller

/-!
# The functions on the covering space of a relative Fargues–Fontaine curve

For an affinoid perfectoid space `S = Spa(R, R⁺)` over a perfect field `k` of characteristic `p` and
a pseudo-uniformizer `ϖ`, the curve `X_S` for `ℚ_p` is the quotient by Frobenius of the locus
`Y_S = {p[ϖ] ≠ 0}` of `Spa W(R⁺)`. This file gives the ring `𝒪(Y_S)` with its Frobenius, with the
fraction field of `W(k)` inside it.

## Main definitions

* `ComplementaryLemmas.CurveFunctions p ϖ`: the ring `𝒪(Y_S)`, for a pseudo-uniformizer `ϖ` of `R⁺`.
* `ComplementaryLemmas.CurveFunctions.frobeniusAlgEquiv`: its Frobenius.
* `ComplementaryLemmas.CurveFunctions.ofFractionAlgHom`: the fraction field of `W(k)` in `𝒪(Y_S)`.
* `ComplementaryLemmas.CurveFunctions.mapAlgHom`: the pull-back of functions along a map of spaces.
-/

noncomputable section

universe u

open WittVector
open scoped Isocrystal

namespace ComplementaryLemmas

variable (p : ℕ) [Fact p.Prime]

/-- The ring `𝒪(Y_S)` of functions on the covering space `Y_S = {p[ϖ] ≠ 0} ⊆ Spa W(O)` of the
Fargues–Fontaine curve over `S = Spa(O[1/ϖ], O)`. -/
def CurveFunctions {O : Type u} [CommRing O] (ϖ : O) : Type u :=
  CoverFunctions (p : WittVector p O) (teichmuller p ϖ)

namespace CurveFunctions

variable {O O' O'' : Type u} [CommRing O] [CommRing O'] [CommRing O''] {ϖ : O} {ϖ' : O'} {ϖ'' : O''}

instance : CommRing (CurveFunctions p ϖ) :=
  inferInstanceAs (CommRing (CoverFunctions (p : WittVector p O) (teichmuller p ϖ)))

instance : TopologicalSpace (CurveFunctions p ϖ) :=
  inferInstanceAs (TopologicalSpace (CoverFunctions (p : WittVector p O) (teichmuller p ϖ)))

variable (ϖ) in
/-- The function on `Y_S` given by a Witt vector. -/
def of : WittVector p O →+* CurveFunctions p ϖ := CoverFunctions.of _ _

variable {p}

theorem isCoverMap {f : O →+* O'} (hf : SameZeros (f ϖ) ϖ') :
    IsCoverMap (p : WittVector p O) (teichmuller p ϖ) (p : WittVector p O') (teichmuller p ϖ')
      (WittVector.map f) :=
  ⟨map_natCast _ p, by rw [map_teichmuller]; exact hf.map (teichmuller p)⟩

/-- The pull-back of functions along a map of perfectoid spaces. -/
def map (f : O →+* O') (hf : SameZeros (f ϖ) ϖ') : CurveFunctions p ϖ →+* CurveFunctions p ϖ' :=
  CoverFunctions.map (isCoverMap hf)

theorem map_of {f : O →+* O'} (hf : SameZeros (f ϖ) ϖ') (a : WittVector p O) :
    map f hf (of p ϖ a) = of p ϖ' (WittVector.map f a) := CoverFunctions.map_of _ _

theorem map_id {f : O →+* O} (h : f = .id O) (hf : SameZeros (f ϖ) ϖ) :
    map f hf = .id (CurveFunctions p ϖ) := by
  subst h
  have h : WittVector.map (p := p) (.id O) = .id (WittVector p O) := WittVector.map_id O
  rw [map]
  simp only [h]
  exact CoverFunctions.map_id _ _

theorem map_comp {f : O →+* O'} {g : O' →+* O''} {l : O →+* O''} (h : g.comp f = l)
    (hf : SameZeros (f ϖ) ϖ') (hg : SameZeros (g ϖ') ϖ'') (hl : SameZeros (l ϖ) ϖ'') :
    (map g hg).comp (map f hf) = (map l hl : CurveFunctions p ϖ →+* CurveFunctions p ϖ'') := by
  subst h
  exact CoverFunctions.map_comp _ _

/-- The isomorphism of rings of functions given by an isomorphism of perfectoid spaces. -/
def mapEquiv (e : O ≃+* O') (he : SameZeros (e ϖ) ϖ') :
    CurveFunctions p ϖ ≃+* CurveFunctions p ϖ' :=
  have he' : SameZeros ((e.symm : O' →+* O) ϖ') ϖ := by
    have h := (he.map e.symm.toMonoidHom).symm
    exact (e.symm_apply_apply ϖ) ▸ h
  .ofRingHom (map (e : O →+* O') he) (map (e.symm : O' →+* O) he')
    ((map_comp e.comp_symm he' he (.refl ϖ')).trans (map_id rfl _))
    ((map_comp e.symm_comp he he' (.refl ϖ)).trans (map_id rfl _))

section Frobenius

variable (k : Type) [Field k] [CharP k p] [Algebra k O] [Algebra k O']

variable (O p) in
/-- The Frobenius automorphism `x ↦ x ^ p` of a perfect `k`-algebra. -/
def frobeniusEquivOfAlgebra [PerfectRing O p] : O ≃+* O where
  __ := Equiv.ofBijective (fun x : O => x ^ p) PerfectRing.bijective_frobenius
  map_mul' x y := mul_pow x y p
  map_add' x y := by
    obtain h | h := subsingleton_or_nontrivial O
    · exact Subsingleton.elim _ _
    · have := charP_of_injective_algebraMap (algebraMap k O).injective p
      exact add_pow_char x y p

variable (ϖ) in
theorem sameZeros_frobenius [PerfectRing O p] : SameZeros (frobeniusEquivOfAlgebra p O k ϖ) ϖ :=
  ⟨⟨p, dvd_rfl⟩, 1, (dvd_pow_self ϖ (Fact.out : p.Prime).ne_zero).trans (pow_one _).symm.dvd⟩

variable (ϖ) in
/-- The Frobenius of `Y_S`, on functions. -/
def frobeniusEquiv [PerfectRing O p] : CurveFunctions p ϖ ≃+* CurveFunctions p ϖ :=
  mapEquiv (frobeniusEquivOfAlgebra p O k) (sameZeros_frobenius ϖ k)

theorem frobeniusEquiv_of [PerfectRing O p] (a : WittVector p O) : frobeniusEquiv ϖ k (of p ϖ a) =
    of p ϖ (WittVector.map (frobeniusEquivOfAlgebra p O k : O →+* O) a) :=
  map_of (sameZeros_frobenius ϖ k) a

variable [PerfectRing k p]

variable (ϖ) in
theorem isUnit_of {a : WittVector p k} (ha : a ≠ 0) :
    IsUnit ((of p ϖ).comp (WittVector.map (algebraMap k O)) a) := by
  obtain ⟨n, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha
  rw [map_mul, map_pow, map_natCast]
  refine (IsUnit.pow n ?_).mul (u.isUnit.map _)
  rw [← map_natCast (of p ϖ)]
  exact CoverFunctions.isUnit_of_left

variable (ϖ) in
/-- The fraction field of `W(k)` in the functions on `Y_S`. -/
def ofFraction : K(p, k) →+* CurveFunctions p ϖ :=
  IsLocalization.lift (M := nonZeroDivisors (WittVector p k))
    fun a => isUnit_of ϖ k (nonZeroDivisors.ne_zero a.2)

theorem ofFraction_algebraMap (a : WittVector p k) :
    ofFraction ϖ k (algebraMap _ _ a) = of p ϖ (WittVector.map (algebraMap k O) a) :=
  IsLocalization.lift_eq _ a

theorem frobeniusEquiv_ofFraction [PerfectRing O p] (a : K(p, k)) :
    frobeniusEquiv ϖ k (ofFraction ϖ k a) = ofFraction ϖ k (φ(p, k) a) := by
  have h : ((frobeniusEquiv (p := p) ϖ k : CurveFunctions p ϖ →+* CurveFunctions p ϖ).comp
      (ofFraction ϖ k)) = (ofFraction ϖ k).comp (φ(p, k) : K(p, k) →+* K(p, k)) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (WittVector p k)) (RingHom.ext fun a => ?_)
    simp only [RingHom.comp_apply]
    rw [ofFraction_algebraMap]
    have h₁ : (φ(p, k) : K(p, k) →+* K(p, k)) (algebraMap _ _ a) =
        algebraMap _ _ (WittVector.frobenius a) :=
      IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a
    rw [h₁, ofFraction_algebraMap]
    refine (frobeniusEquiv_of k _).trans (congrArg (of p ϖ) ?_)
    rw [WittVector.frobenius_eq_map_frobenius]
    ext n
    simp only [WittVector.map_coeff]
    exact (map_pow (algebraMap k O) _ p).symm
  exact RingHom.congr_fun h a

/-- The functions on `Y_S` as an algebra over the fixed field of Frobenius. -/
instance : Algebra (FractionRing.frobeniusFixedField p k) (CurveFunctions p ϖ) :=
  ((ofFraction ϖ k).comp (Subfield.subtype _)).toAlgebra

variable (ϖ) in
/-- The fraction field of `W(k)` in the functions on `Y_S`, as a map of algebras. -/
def ofFractionAlgHom : K(p, k) →ₐ[FractionRing.frobeniusFixedField p k] CurveFunctions p ϖ :=
  { ofFraction ϖ k with commutes' := fun _ => rfl }

variable (ϖ) in
/-- The Frobenius of `Y_S` on functions, as an automorphism of algebras. -/
def frobeniusAlgEquiv [PerfectRing O p] :
    CurveFunctions p ϖ ≃ₐ[FractionRing.frobeniusFixedField p k] CurveFunctions p ϖ :=
  { frobeniusEquiv ϖ k with
    commutes' := fun c => (frobeniusEquiv_ofFraction k (c : K(p, k))).trans
      (congrArg (ofFraction ϖ k) c.2) }

variable {k}

theorem map_ofFraction (f : O →ₐ[k] O') (hf : SameZeros (f ϖ) ϖ') (a : K(p, k)) :
    map (f : O →+* O') hf (ofFraction ϖ k a) = ofFraction ϖ' k a := by
  have h : ((map (f : O →+* O') hf : CurveFunctions p ϖ →+* CurveFunctions p ϖ').comp
      (ofFraction ϖ k)) = ofFraction ϖ' k := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (WittVector p k)) (RingHom.ext fun a => ?_)
    simp only [RingHom.comp_apply]
    rw [ofFraction_algebraMap, ofFraction_algebraMap]
    refine (map_of _ _).trans (congrArg (of p ϖ') ?_)
    ext n
    simp only [WittVector.map_coeff]
    exact f.commutes _
  exact RingHom.congr_fun h a

/-- The pull-back of functions along a map of perfectoid spaces over `k`. -/
def mapAlgHom (f : O →ₐ[k] O') (hf : SameZeros (f ϖ) ϖ') :
    CurveFunctions p ϖ →ₐ[FractionRing.frobeniusFixedField p k] CurveFunctions p ϖ' :=
  { map (f : O →+* O') hf with commutes' := fun c => map_ofFraction f hf (c : K(p, k)) }

theorem frobenius_map [PerfectRing O p] [PerfectRing O' p] (f : O →ₐ[k] O')
    (hf : SameZeros (f ϖ) ϖ') (x : CurveFunctions p ϖ) :
    frobeniusAlgEquiv ϖ' k (mapAlgHom f hf x) = mapAlgHom f hf (frobeniusAlgEquiv ϖ k x) := by
  have h : (frobeniusEquivOfAlgebra p O' k : O' →+* O').comp (f : O →+* O') =
      (f : O →+* O').comp (frobeniusEquivOfAlgebra p O k : O →+* O) :=
    RingHom.ext fun a => (map_pow f a p).symm
  have hl := (hf.map (frobeniusEquivOfAlgebra p O' k).toMonoidHom).trans (sameZeros_frobenius ϖ' k)
  exact RingHom.congr_fun ((map_comp rfl hf (sameZeros_frobenius ϖ' k) hl).trans
    (map_comp h.symm (sameZeros_frobenius ϖ k) hf hl).symm) x

end Frobenius

end CurveFunctions

end ComplementaryLemmas
