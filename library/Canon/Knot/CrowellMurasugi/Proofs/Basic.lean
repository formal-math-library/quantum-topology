/-
Alternating links: genus, breadth and coefficients from one diagram.
-/
import Canon.Algebra.LaurentBreadth
import Canon.Bridge.Proofs.Knot.SeifertCircleSurface
import Canon.Knot.CrowellMurasugi.Statements
import Canon.Knot.LinkGenus
import Canon.Lemmas.Knot.CrowellMurasugi.Coefficients
import Canon.Lemmas.Knot.CrowellMurasugi.SurfaceMatrixSize
import Canon.Lemmas.Knot.SplitDiagram

/-!
# Alternating links: the common part of the theorems of Crowell and Murasugi

The surface of Seifert's algorithm bounds the genus from above
(`Knot.exists_isOrientedSurface_seifertCircles`), and the coefficients of `det (V - t Vᵀ)`
(`Knot.CrowellMurasugi.exists_coeff_seifertAlexander`) bound it from below, since their exponents
lie between `0` and the size of `V`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial

namespace Knot

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The breadth from the two extreme exponents. -/
theorem breadth_eq_of_forall_coeff_eq_zero {f : LaurentPolynomial ℤ} {a b : ℤ}
    (ha : f.coeff a ≠ 0) (hb : f.coeff b ≠ 0) (h : ∀ k, k < a ∨ b < k → f.coeff k = 0) :
    breadth f = ((b - a).toNat : ℕ) := by
  have hne : f.coeff.support.Nonempty := ⟨a, Finsupp.mem_support_iff.2 ha⟩
  have hmem : ∀ k ∈ f.coeff.support, a ≤ k ∧ k ≤ b := fun k hk =>
    ⟨not_lt.1 fun h' => Finsupp.mem_support_iff.1 hk (h k (Or.inl h')),
      not_lt.1 fun h' => Finsupp.mem_support_iff.1 hk (h k (Or.inr h'))⟩
  rw [breadth, dif_pos hne,
    (Finset.max'_eq_iff _ _ _).2 ⟨Finsupp.mem_support_iff.2 hb, fun k hk => (hmem k hk).2⟩,
    (Finset.min'_eq_iff _ _ _).2 ⟨Finsupp.mem_support_iff.2 ha, fun k hk => (hmem k hk).1⟩]

/-- A non-split alternating link has a Seifert matrix, from the surface of Seifert's algorithm. -/
theorem exists_isSeifertMatrix_of_isAlternating (hn : 0 < n) (hs : ¬L.IsSplitLink)
    (hL : L.IsAlternating) :
    ∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V := by
  obtain ⟨D, o, hD, -⟩ := hL
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨F, ν, g, hF, hg, -⟩ := exists_isOrientedSurface_seifertCircles L hD
    (hD.isConnected_of_not_isSplitLink hn hs)
  obtain ⟨S, hS⟩ := hF.exists_onSurface_of_isOfType hg
  exact ⟨_, S, F, ν, hF, hS⟩

/-- For a non-split link with an alternating diagram `(D, o)` the diagram is connected, twice the
genus is `c - s - n + 2`, and every Seifert matrix has alternating coefficients on an interval of
length `c - s + 1`. -/
theorem two_mul_genus_add_card_circle_eq (hn : 0 < n) (hs : ¬L.IsSplitLink) {D : Diagram.PD}
    {o : D.Orientation} (hD : D.IsDiagramOf o L) (ha : D.IsAlternating) :
    D.IsConnected ∧
      2 * L.genus + n + Fintype.card (D.Circle (D.seifertResolution o)) = D.numCrossings + 2 ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V →
        ∃ (a : ℤ) (d : ℕ),
          d + Fintype.card (D.Circle (D.seifertResolution o)) = D.numCrossings + 1 ∧
          V.seifertAlexander.coeff a ≠ 0 ∧ V.seifertAlexander.coeff (a + d) ≠ 0 ∧
          (∀ k : ℤ, k < a ∨ a + d < k → V.seifertAlexander.coeff k = 0) ∧
          ∀ i : ℕ, i < d →
            V.seifertAlexander.coeff (a + i) * V.seifertAlexander.coeff (a + i + 1) < 0 := by
  have hconn : D.IsConnected := hD.isConnected_of_not_isSplitLink hn hs
  have hcoeff : ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V → _ :=
    fun r V hV => CrowellMurasugi.exists_coeff_seifertAlexander hn hV hD ha hconn
  refine ⟨hconn, ?_, hcoeff⟩
  -- Seifert's algorithm
  obtain ⟨F, ν, g, hF, hg, hcount⟩ := exists_isOrientedSurface_seifertCircles L hD hconn
  have hle : L.genus ≤ g := Nat.sInf_le ⟨F, ν, hF, hg⟩
  -- a surface of least genus
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨F', ν', hF', hg'⟩ := Nat.sInf_mem (s := {g | ∃ F ν,
    IsSeifertMatrix.IsOrientedSurface L F ν ∧ Surface.IsOfType F g (m + 1) 0}) ⟨g, F, ν, hF, hg⟩
  obtain ⟨A, hA'⟩ := hF'.exists_onSurface_of_isOfType hg'
  have hA : IsSeifertMatrix L A := ⟨F', ν', hF', hA'⟩
  obtain ⟨a, d, hd, hlo, hhi, -, -⟩ := hcoeff _ A hA
  have h1 : 0 ≤ a := not_lt.1 fun h =>
    hlo (CrowellMurasugi.coeff_seifertAlexander_eq_zero A (Or.inl h))
  have h2 : a + d ≤ (2 * L.genus + m : ℕ) := not_lt.1 fun h =>
    hhi (CrowellMurasugi.coeff_seifertAlexander_eq_zero A
      (Or.inr (by rwa [Fintype.card_fin])))
  omega

end Knot
