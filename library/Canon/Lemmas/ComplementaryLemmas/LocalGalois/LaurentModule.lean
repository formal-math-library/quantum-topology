import Canon.Lemmas.ComplementaryLemmas.LocalGalois.ArtinSchreierStalk
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.Coinduced
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.TameExtension
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Laumon's modules `L_r(a(π))`

The module `L_r(a(π))` of a datum `D` has dimension `r` (`finrank_module`); an element of `k((π))`
whose pole order is positive and prime to `p` is not of the form `b^p - b`
(`pow_sub_ne_of_order`), so the group `G₁` acts nontrivially on `L_1(a(π₁))`
(`exists_rankOne_ne_one`).
-/

open HahnSeries Module

noncomputable section

namespace ComplementaryLemmas.LocalGalois

open LocalGaloisGroup

variable {E k Ks : Type*} [Field E] [Field k] [Field Ks] [Algebra (LaurentSeries k) Ks]
  [IsSepClosure (LaurentSeries k) Ks] {p : ℕ} [Fact p.Prime] [CharP k p]
  (D : LaurentDatum E k Ks p)

omit [IsSepClosure (LaurentSeries k) Ks] [Fact p.Prime] in
variable (k Ks p) in
include k in
/-- `Ks` has the characteristic of `k`. -/
theorem charP_extension : CharP Ks p :=
  charP_of_injective_ringHom (f := (algebraMap (LaurentSeries k) Ks).comp (HahnSeries.C : k →+* _))
    (RingHom.injective _) p

/-- The embedding of `k((π₁))` in `Ks` as a map of extensions of `k((π))`. -/
def tameEmbedding : TameField k D.r →ₐ[LaurentSeries k] Ks :=
  { (D.embedding : TameField k D.r →+* Ks) with commutes' := D.embedding_laurentPower }

/-- `G₁` is the Galois group of `Ks` over the image of `k((π₁))`. -/
theorem fixingSubgroup_fieldRange : (tameEmbedding D).fieldRange.fixingSubgroup = D.G₁ := rfl

/-- `G₁` has index `r`. -/
theorem index_G₁ : D.G₁.index = D.r := by
  have : IsGalois (LaurentSeries k) Ks := IsSepClosure.isGalois
  rw [← fixingSubgroup_fieldRange, index_fixingSubgroup_fieldRange]

instance : D.G₁.FiniteIndex := ⟨by rw [index_G₁]; exact D.r.ne_zero⟩

/-- `L_r(a(π))` has dimension `r`. -/
theorem finrank_module :
    finrank E (Representation.coindV D.G₁.subtype D.rankOne) = D.r := by
  have : IsSepClosed Ks := IsSepClosure.sep_closed (LaurentSeries k)
  have : CharP Ks p := charP_extension k Ks p
  have h := ArtinSchreier.finrank_stalk D.ψ (D.embedding D.a)
  have : FiniteDimensional E (ArtinSchreier.stalk D.ψ (D.embedding D.a)) :=
    .of_finrank_pos (by omega)
  rw [finrank_coindV, h, index_G₁, mul_one]

/-- If `c` has a pole of order prime to `p` and `z^p - z = c(π₁)`, then `z` is moved by `G₁`. -/
theorem exists_apply_ne {c : LaurentSeries k} {s : ℕ} (hs : 0 < s) (hsp : s.Coprime p)
    (hc : c.order = -(s : ℤ)) {z : Ks} (hz : z ^ p - z = D.embedding c) :
    ∃ σ : D.G₁, σ.1 z ≠ z := by
  have : IsGalois (LaurentSeries k) Ks := IsSepClosure.isGalois
  obtain ⟨σ, hσ, hz⟩ := exists_fixingSubgroup_apply_ne (tameEmbedding D) hs hsp hc hz
  exact ⟨⟨σ, hσ⟩, hz⟩

omit [CharP k p] in
/-- A nontrivial character of `𝔽_p` is injective. -/
theorem addChar_ne_one {ψ : AddChar (ZMod p) E} (hψ : ψ ≠ 1) {x : ZMod p} (hx : x ≠ 0) :
    ψ x ≠ 1 := fun h => hψ (by
  ext y
  have e : y = (y * x⁻¹).val • x := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hx]
  rw [e, AddChar.map_nsmul_eq_pow, h, one_pow, AddChar.one_apply])

/-- Some element of `G₁` acts nontrivially on `L_1(a(π₁))`. -/
theorem exists_rankOne_ne_one : ∃ σ : D.G₁, D.rankOne σ ≠ 1 := by
  have : IsSepClosed Ks := IsSepClosure.sep_closed (LaurentSeries k)
  have : CharP Ks p := charP_extension k Ks p
  obtain ⟨y⟩ := ArtinSchreier.nonempty_root (p := p) (D.embedding D.a)
  obtain ⟨σ, hσ⟩ := exists_apply_ne D D.s.pos D.coprime.2 D.order_a y.2
  have hσy : (σ.1 (y : Ks)) ^ p - σ.1 (y : Ks) = D.embedding D.a := by
    rw [← map_pow, ← map_sub, y.2]
    exact σ.2 ⟨_, D.a, rfl⟩
  obtain ⟨i, hi⟩ := ArtinSchreier.exists_eq_add_natCast ⟨_, hσy⟩ y
  have hi0 : (i : ZMod p) ≠ 0 := fun h0 => hσ (by
    have h1 : (i : Ks) = 0 :=
      (CharP.cast_eq_zero_iff Ks p i).2 ((CharP.cast_eq_zero_iff _ p i).1 h0)
    rw [h1, add_zero] at hi
    exact hi.symm)
  refine ⟨σ, fun h => ?_⟩
  have h1 := ArtinSchreier.finrank_stalk D.ψ (D.embedding D.a)
  have : Nontrivial (ArtinSchreier.stalk D.ψ (D.embedding D.a)) := nontrivial_of_finrank_pos
    (h1.symm ▸ one_pos)
  obtain ⟨φ, hφ⟩ := exists_ne (0 : ArtinSchreier.stalk D.ψ (D.embedding D.a))
  have h2 := ArtinSchreier.representation_apply D.ψ (fun σ : D.G₁ => σ.2 ⟨_, D.a, rfl⟩) (σ := σ) y
    (i := i) (eq_sub_of_add_eq hi.symm) φ
  rw [show ArtinSchreier.representation D.ψ (fun σ : D.G₁ => σ.2 ⟨_, D.a, rfl⟩) σ = 1 from h] at h2
  exact addChar_ne_one D.ψ_ne_one hi0
    (smul_left_injective E hφ (h2.symm.trans (one_smul E φ).symm))

variable (k Ks) in
/-- For `r` and `s` prime to `p` and a nontrivial character `ψ` there is a datum of rank `r` with a
pole of order `s`. -/
theorem exists_laurentDatum {ψ : AddChar (ZMod p) E} (hψ : ψ ≠ 1) {r s : ℕ+}
    (hr : (r : ℕ).Coprime p) (hs : (s : ℕ).Coprime p) :
    ∃ D : LaurentDatum E k Ks p, D.r = r ∧ D.s = s ∧ D.ψ = ψ := by
  obtain ⟨e, he⟩ := exists_embedding k r Ks fun h => (Fact.out : p.Prime).one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes hr ((CharP.cast_eq_zero_iff k p _).1 h) dvd_rfl)
  exact ⟨{ r := r, s := s, coprime := ⟨hr, hs⟩, a := single (-(s : ℤ)) 1,
           order_a := order_single one_ne_zero, embedding := e, embedding_laurentPower := he,
           ψ := ψ, ψ_ne_one := hψ }, rfl, rfl, rfl⟩

end ComplementaryLemmas.LocalGalois
