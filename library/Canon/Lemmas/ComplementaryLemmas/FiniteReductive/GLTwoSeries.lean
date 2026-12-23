import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.CentralizerInduction
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DualCharacters
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoDualTori
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoUnipotent
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.RootsOfUnity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Lusztig series of `GL₂` over the field with two elements
-/

noncomputable section

universe u

open HopfAlgebra

namespace ComplementaryLemmas

section General

variable {k : Type u} [Field k] [IsAlgClosed k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.Finite ℤ X] [Module.Finite ℤ Y] {𝒢 : ReductiveGroupWithFrobenius k H ι X Y}
  {𝒢' : ReductiveGroupWithFrobenius k H' ι Y X} {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (D : DeligneLusztigDatum 𝒢 𝒢' K)

/-- The trivial character corresponds to the element `1`. -/
theorem isDualAt_one (P : DualTori 𝒢.frobenius 𝒢'.frobenius ι X Y) (M : Subgroup (Points k H k)) :
    D.IsDualAt P (M := M) 1 1 :=
  ⟨0, 0, fun y => by simp, fun g t _ => by simp, by
    have h : D.root.comp (0 : Y →+ ℚ).toMultiplicative = 1 := MonoidHom.ext fun _ => map_one D.root
    rw [h]
    exact (torusPoint_one P.splitting'.torus).symm⟩

variable [Finite ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))]

/-- The characters in the series of `1` are unipotent. -/
theorem lusztigSeries_one_subset :
    D.lusztigSeries (ConjClasses.mk 1) ⊆ DeligneLusztigDatum.unipotentCharacters 𝒢.frobenius K := by
  rintro χ ⟨T, θ, T', t, ⟨P, -, hT, -, hP⟩, ht, hχ⟩
  obtain rfl : t = 1 := isConj_one_left.1 (ConjClasses.mk_eq_mk_iff_isConj.1 ht)
  refine ⟨T, ?_⟩
  have hθ (g : T.fixed) : θ g = 1 := by
    obtain ⟨t, ht⟩ : ((g : (pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) : Points k H k) ∈
      Set.range P.point := hT ▸ g.2
    exact hP.apply_eq_one ht
  simpa only [hθ, Units.val_one] using hχ

/-- The series of `1` consists of the unipotent characters, if each stable maximal torus is in duality with
one of the dual group. -/
theorem lusztigSeries_one_eq (h : ∀ T : FrobeniusTorus 𝒢.frobenius, ∃ P : DualTori _ _ ι X Y,
      D.dualTori.IsConj P ⊤ ⊤ ∧ Set.range P.point = T.torus ∧
        ∃ T' : FrobeniusTorus 𝒢'.frobenius, Set.range P.point' = T'.torus) :
    D.lusztigSeries (ConjClasses.mk 1) = DeligneLusztigDatum.unipotentCharacters 𝒢.frobenius K := by
  refine (lusztigSeries_one_subset D).antisymm ?_
  rintro χ ⟨T, hχ⟩
  obtain ⟨P, hP, hT, T', hT'⟩ := h T
  refine ⟨T, 1, T', 1, ⟨P, hP, hT, hT', isDualAt_one D P _⟩, rfl, ?_⟩
  simpa using hχ

end General

namespace GLTwoFrobenius

open RootsOfUnity

/-- The Deligne–Lusztig datum of `GL₂` over an algebraic closure of the field with `p` elements exists,
with the complex numbers as coefficients. -/
theorem exists_datum (k : Type) [Field k] [IsAlgClosed k] (p f : ℕ) [Fact p.Prime] [CharP k p]
    (hf : 1 ≤ f) (hk : ∀ a : k, a ≠ 0 → IsOfFinOrder a) :
    ∃ D : DeligneLusztigDatum (withFrobenius k p f hf) (dualWithFrobenius k p f hf) ℂ,
      D.dualTori = dualTori k p f := by
  obtain ⟨root, emb, hroot, hemb⟩ := exists_root_embedding (k := k) p hk
  exact ⟨⟨dualTori k p f, root, by rwa [ringChar.eq k p], emb, fun a _ => hemb a⟩, rfl⟩

variable {k : Type} [Field k] [IsAlgClosed k] {p f : ℕ} [Fact p.Prime] [CharP k p] {hf : 1 ≤ f}
  {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  (D : DeligneLusztigDatum (withFrobenius k p f hf) (dualWithFrobenius k p f hf) K)
  [Finite ((pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _))]

/-- The series of `1` consists of the unipotent characters of `GL₂(q)`. -/
theorem lusztigSeries_one (hD : D.dualTori = dualTori k p f) :
    D.lusztigSeries (ConjClasses.mk 1) =
      DeligneLusztigDatum.unipotentCharacters (frobenius k p f) K := by
  refine lusztigSeries_one_eq D fun T => ?_
  obtain ⟨P, hP, h1, h2⟩ := exists_isConj hf T
  exact ⟨P, hD ▸ hP, h1, T, h2⟩

end GLTwoFrobenius

end ComplementaryLemmas

end
