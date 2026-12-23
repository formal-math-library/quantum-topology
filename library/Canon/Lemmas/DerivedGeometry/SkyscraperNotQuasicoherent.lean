import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization
import Canon.Lemmas.ClassicalLanglands.SkyscraperModules
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# A skyscraper that is not quasi-coherent

The skyscraper at the point `(2)` of `Spec ℤ` with value the local ring is not quasi-coherent:
its section one vanishes on the complement of the point and no power of `2` kills it.
-/

noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Modules

/-- The point `(2)` of `Spec ℤ`. -/
def pointTwoInt : Spec (CommRingCat.of ℤ) :=
  show PrimeSpectrum ℤ from
    ⟨Ideal.span {2},
      (Ideal.span_singleton_prime (by norm_num)).2 (Nat.prime_iff_prime_int.1 Nat.prime_two)⟩

/-- The skyscraper at `(2)` with value the local ring is not quasi-coherent. -/
theorem not_isQuasicoherent_skyscraper_pointTwoInt :
    ¬ SheafOfModules.IsQuasicoherent (R := (Spec (CommRingCat.of ℤ)).ringCatSheaf)
      (skyscraper pointTwoInt) := by
  intro h
  let M : (Spec (CommRingCat.of ℤ)).Modules := skyscraper pointTwoInt
  have : M.IsQuasicoherent := h
  let e := Scheme.ΓSpecIso (CommRingCat.of ℤ)
  let f : Γ(Spec (CommRingCat.of ℤ), ⊤) := e.inv 2
  have hnot : pointTwoInt ∉ (Spec (CommRingCat.of ℤ)).basicOpen f := by
    rw [basicOpen_eq_of_affine]
    intro hmem
    exact hmem (Ideal.subset_span rfl)
  let t : Γ(M, ⊤) := fun _ => (1 : (Spec (CommRingCat.of ℤ)).presheaf.stalk pointTwoInt)
  obtain ⟨n, hn⟩ := (isLocalizingOn_of_isAffineOpen (M := M)
    (isAffineOpen_top _)).exists_torsion f t (funext fun hx => absurd hx.down hnot)
  have hgerm : (Spec (CommRingCat.of ℤ)).presheaf.germ ⊤ pointTwoInt trivial (f ^ n) * 1 = 0 :=
    congrFun hn ⟨trivial⟩
  rw [mul_one] at hgerm
  let L := (Spec (CommRingCat.of ℤ)).presheaf.stalk pointTwoInt
  let : Algebra ℤ L :=
    (e.inv ≫ (Spec (CommRingCat.of ℤ)).presheaf.Γgerm pointTwoInt).hom.toAlgebra
  let x : PrimeSpectrum ℤ := pointTwoInt
  have hloc : IsLocalization.AtPrime L x.asIdeal := StructureSheaf.IsLocalization.to_stalk ℤ x
  have h0 : algebraMap ℤ L ((2 : ℤ) ^ n) = algebraMap ℤ L 0 := by
    rw [map_zero, ← hgerm]
    change (Spec (CommRingCat.of ℤ)).presheaf.Γgerm pointTwoInt (e.inv ((2 : ℤ) ^ n)) = _
    rw [map_pow]
    rfl
  exact pow_ne_zero n (two_ne_zero (α := ℤ))
    (IsLocalization.injective L x.asIdeal.primeCompl_le_nonZeroDivisors h0)

end AlgebraicGeometry.Scheme.Modules

end
