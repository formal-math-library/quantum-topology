/-
The structure of the varieties of Cautis and Kamnitzer: proof.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety.Statements
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Bundle
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.LineModel
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Springer
import Canon.Lemmas.LinearAlgebra.TwoBlockJordanType

/-!
# The varieties `Y_n` as iterated projective line bundles: proof
-/

open CategoryTheory AlgebraicGeometry

namespace CautisKamnitzer

/-- The varieties `Y_n` are iterated projective line bundles.

Route: the source's argument, which cites no lemma: `L k` lies in `z⁻¹(L k)`
(`Chain.last_le_preimageLast`), the quotient has rank two (`Chain.lastQuotient_isRankTwo`), the next
members are exactly its line subbundles (`Chain.isLineSubbundle_last`,
`Chain.existsUnique_of_isLineSubbundle`), and `Y_n` does not depend on `N`
(`exists_iso_agreeBelow`). Departures: the source's variety is built as a scheme glued from the
charts of frames (`nonempty_pointsModel_chainScheme`), whose geometry every model shares
(`geometry_of_pointsModel`); `Y_1` and the Springer fibre are identified by charts and equations
(`nonempty_iso_projectiveLine`, `exists_springerFibre`). -/
theorem exists_pointsModel_isIteratedLineBundle_proved :
    (∀ N n : ℕ, n ≤ N →
      (∃ (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)), Nonempty (PointsModel N n p)) ∧
      (∀ (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)), PointsModel N n p →
        SmoothOfRelativeDimension n p ∧ IsIntegral Y ∧ ConnectedSpace Y ∧
          IsProjectiveOverComplex p) ∧
      (∀ (A : Type) [CommRing A] [Algebra ℂ A],
        LinearMap.ker (shift A N ^ n) =
            Submodule.span A {v | ∃ (b : Fin 2) (j : Fin N), (j : ℕ) < n ∧ v = Pi.single (b, j) 1} ∧
          ∀ (L : Chain A N n) (i : Fin (n + 1)), L.space i ≤ LinearMap.ker (shift A N ^ n)) ∧
      (∀ N' : ℕ, n ≤ N' → ∀ (Y Y' : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)) (p' : Y' ⟶ Spec (.of ℂ))
        (P : PointsModel N n p) (P' : PointsModel N' n p'),
        ∃ e : Y ≅ Y', e.hom ≫ p' = p ∧ ∀ (A : Type) [CommRing A] [Algebra ℂ A]
          (g : complexAlgebraPoints p A) (g' : complexAlgebraPoints p' A), g'.1 = g.1 ≫ e.hom →
            (P.pointsEquiv A g).AgreeBelow n (P'.pointsEquiv A g'))) ∧
    (∀ (N : ℕ) (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)), PointsModel N 0 p → IsIso p) ∧
    (∀ N k : ℕ, k + 1 ≤ N →
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N k),
        L.space (Fin.last k) ≤ L.preimageLast ∧ Module.Finite A L.lastQuotient ∧
          Module.Projective A L.lastQuotient ∧
          (∀ q : PrimeSpectrum A, Module.rankAtStalk L.lastQuotient q = 2) ∧
          (∀ (B : Type) [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (L' : Chain B N k),
            IsBaseChange f.toRingHom L L' → L'.preimageLast =
              Submodule.span B ((fun v => f ∘ v) '' (L.preimageLast : Set (Fin 2 × Fin N → A)))) ∧
          (∀ L₁ : Chain A N (k + 1), L₁.truncate = L →
            L.IsLineSubbundle (L₁.space (Fin.last (k + 1)))) ∧
          ∀ P, L.IsLineSubbundle P →
            ∃! L₁ : Chain A N (k + 1), L₁.truncate = L ∧ L₁.space (Fin.last (k + 1)) = P) ∧
      (∀ (Y Y₁ : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)) (p₁ : Y₁ ⟶ Spec (.of ℂ))
        (P : PointsModel N k p) (P₁ : PointsModel N (k + 1) p₁),
        ∃ π : Y₁ ⟶ Y, π ≫ p = p₁ ∧ ∀ (A : Type) [CommRing A] [Algebra ℂ A]
          (g : complexAlgebraPoints p A) (g₁ : complexAlgebraPoints p₁ A), g.1 = g₁.1 ≫ π →
            P.pointsEquiv A g = (P₁.pointsEquiv A g₁).truncate)) ∧
    (∀ (N : ℕ) (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)), 1 ≤ N → PointsModel N 1 p →
      Nonempty (Over.mk p ≅ complexProjectiveSpace 1)) ∧
    ∀ N m : ℕ, 2 * m ≤ N →
      (∃ hz : ∀ v ∈ LinearMap.ker (shift ℂ N ^ m), shift ℂ N v ∈ LinearMap.ker (shift ℂ N ^ m),
        Module.End.HasTwoBlockJordanType ((shift ℂ N).restrict hz) m) ∧
      ∃ (S : Scheme.{0}) (s : S ⟶ Spec (.of ℂ)) (PS : PointsModel m (2 * m) s),
        ∀ (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)) (P : PointsModel N (2 * m) p),
          ∃ ι : S ⟶ Y, IsClosedImmersion ι ∧ ι ≫ p = s ∧
            ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A),
              ((∃ h, g.1 = h ≫ ι) ↔
                (P.pointsEquiv A g).space (Fin.last (2 * m)) = LinearMap.ker (shift A N ^ m)) ∧
              ∀ h : complexAlgebraPoints s A, g.1 = h.1 ≫ ι →
                (PS.pointsEquiv A h).AgreeBelow m (P.pointsEquiv A g) := by
  refine ⟨fun N n hn => ⟨?_, fun Y p P => geometry_of_pointsModel hn P,
      fun A _ _ => ⟨ker_shift_pow_eq_span n, fun L i => L.space_le_ker_shift_pow_length i⟩,
      fun N' hn' Y Y' p p' P P' => exists_iso_agreeBelow hn hn' P P'⟩,
    fun N Y p P => isIso_of_pointsModel_zero P,
    fun N k hk => ⟨fun A _ _ L => ?_, fun Y Y₁ p p₁ P P₁ => exists_truncate_hom P P₁⟩,
    fun N Y p hN P => nonempty_iso_projectiveLine hN P,
    fun N m h => ⟨?_, exists_springerFibre h⟩⟩
  · obtain ⟨m, fr, hfr⟩ := exists_surjective_frames (N := N) (n := n) (by omega)
    exact ⟨chainScheme fr, chainSchemeStr fr, nonempty_pointsModel_chainScheme hfr⟩
  · obtain ⟨h1, h2, h3⟩ := L.lastQuotient_isRankTwo hk
    refine ⟨L.last_le_preimageLast, h1, h2, h3, fun B _ _ f L' hL' => ?_,
      fun L₁ hL₁ => Chain.isLineSubbundle_last hk L₁ hL₁,
      fun P hP => Chain.existsUnique_of_isLineSubbundle hk hP⟩
    rw [Chain.isBaseChange_iff.1 hL']
    exact L.preimageLast_map hk f.toRingHom
  · have hz : ∀ v ∈ LinearMap.ker (shift ℂ N ^ m),
        shift ℂ N v ∈ LinearMap.ker (shift ℂ N ^ m) := fun v hv => by
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
        LinearMap.mem_ker.1 hv, map_zero]
    obtain ⟨e, he⟩ := exists_linearEquiv_ker_shift_pow (m := m) (N := N) (by omega)
    exact ⟨hz, Module.End.hasTwoBlockJordanType_iff_exists_shift.2
      ⟨e, fun v => Subtype.ext (he v)⟩⟩

end CautisKamnitzer
