/-
The polynomial of a banded link is unique, and in the 3-sphere it is the Kauffman bracket.
-/
import Canon.Lemmas.Checks.CyclicExpansion.Proofs.TraceUnique
import Canon.Lemmas.CyclicExpansion.LinkPolynomial
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.WRT.TracePresentation

/-!
# The polynomial of a banded link

The normalised traces of a coloured banded link in a closed oriented 3-manifold are unique, so the
link has at most one polynomial `P_L`: marche-santharoubane-asymptotics, p. 3 to 5.  In the
3-sphere the polynomial exists for all links and colours, and is the coloured Kauffman bracket of
any diagram.

## Main results

* `Checks.CyclicExpansion.isLinkPolynomial_unique`
* `Checks.CyclicExpansion.isLinkPolynomial_iff_eq`
* `Checks.CyclicExpansion.isLinkPolynomial_sphere_iff`
* `Checks.CyclicExpansion.isLinkPolynomial_sphere_two_iff`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Polynomial CyclicExpansion

namespace Checks.CyclicExpansion

/-- **The polynomial of a banded link is unique.**  The banded link may lie in any oriented
3-manifold and have any colours. -/
theorem isLinkPolynomial_unique {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {k : ℕ} {K : Knot.Link (𝓡 3) M k} {TK : Knot.Tube K}
    {c : Fin k → ℕ} {P Q : LaurentPolynomial ℤ} (hP : IsLinkPolynomial o TK c P)
    (hQ : IsLinkPolynomial o TK c Q) : P = Q := by
  obtain ⟨x, hx, hP⟩ := hP
  obtain ⟨y, hy, hQ⟩ := hQ
  refine hP.eq_of_forall_eq hQ fun r hr => ?_
  obtain ⟨A, hA⟩ := WRT.exists_unit_eq_root (r := r) (by omega)
  have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) := ⟨cyclotomic.irreducible_rat (by omega)⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root ((cyclotomic (2 * (2 * r)) ℚ).map (algebraMap ℚ ℂ))
    (by rw [map_cyclotomic]; exact (degree_cyclotomic_pos _ _ (by omega)).ne')
  let φ : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ) →+* ℂ :=
    AdjoinRoot.lift (algebraMap ℚ ℂ) z (by rw [← eval_map]; exact hz)
  exact isColouredLinkTrace_unique φ.injective (hx r hr A hA) (hy r hr A hA)

/-- **The polynomial of the cyclic expansion.**  If `tr` is a sequence of normalised traces of a
banded link and has a cyclic expansion with the polynomial `Q`, then `Q` is the polynomial of the
link, and no other Laurent polynomial is. -/
theorem isLinkPolynomial_iff_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {k : ℕ} {K : Knot.Link (𝓡 3) M k} {TK : Knot.Tube K}
    {c : Fin k → ℕ} {tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (htr : ∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
        WRT.IsColouredLinkTrace A r o TK c (tr (2 * r)))
    {P Q : LaurentPolynomial ℤ} (hQ : HasCyclicExpansionWith tr Q) :
    IsLinkPolynomial o TK c P ↔ P = Q :=
  ⟨fun hP => isLinkPolynomial_unique hP (hQ.isLinkPolynomial htr),
    fun h => h ▸ hQ.isLinkPolynomial htr⟩

/-- A banded link with a diagram, its components renumbered along an equality of their numbers. -/
theorem exists_reindex {k m : ℕ} (hm : m = k)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} (TK : Knot.Tube K)
    {D : Diagram.PD} {oD : D.Orientation} {lab : D.Component → Fin k}
    (hD : WRT.IsMatchedDiagram D oD K lab) :
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L),
      (∀ i, T i = TK (Fin.cast hm i)) ∧
        (∀ i, (T.corePair i).sphereLinkingNumber 0 1 =
          (TK.corePair (Fin.cast hm i)).sphereLinkingNumber 0 1) ∧
        WRT.IsMatchedDiagram D oD L fun s => Fin.cast hm.symm (lab s) := by
  subst hm
  exact ⟨K, TK, fun _ => rfl, fun _ => rfl, hD⟩

/-- **The trace in the 3-sphere.**  The normalised trace of a coloured banded link of the 3-sphere
is the coloured Kauffman bracket of a diagram of the link, at every level. -/
theorem isColouredLinkTrace_sphere {F : Type*} [CommRing F] {A : Fˣ} {r : ℕ} (hr : 2 ≤ r)
    (hA : (cyclotomic (4 * r) F).IsRoot (A : F)) {k : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {TK : Knot.Tube K}
    {D : Diagram.PD} {oD : D.Orientation} {lab : D.Component → Fin k}
    (hD : WRT.IsMatchedDiagram D oD K lab) (c : Fin k → ℕ) :
    WRT.IsColouredLinkTrace A r (Manifold.sphereOrientation 3) TK c
      (LinkPoly.multiBracketAt A D fun s => WRT.bandColor A (c (lab s))
        ((TK.corePair (lab s)).sphereLinkingNumber 0 1 - D.linking oD s s)) := by
  let f (j : Fin k) : ℤ := (TK.corePair j).sphereLinkingNumber 0 1
  obtain ⟨L, T, hT, hfr, hm⟩ := exists_reindex (zero_add k) TK hD
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (Kirby.attachingMap (T.sublink (Fin.castAddEmb k)))
  have hcast (j : Fin k) : Fin.cast (zero_add k) (Fin.natAdd 0 j) = j := by ext; simp
  have hcast' (j : Fin k) : Fin.cast (zero_add k).symm j = Fin.natAdd 0 j := by ext; simp
  have key (d : Fin k → ℕ) : WRT.traceBracket A r D oD (n := 0)
      (fun s => Fin.cast (zero_add k).symm (lab s)) (fun i => f (Fin.cast (zero_add k) i)) d =
        LinkPoly.multiBracketAt A D fun s =>
          WRT.bandColor A (d (lab s)) (f (lab s) - D.linking oD s s) := by
    unfold WRT.traceBracket
    congr 1
    funext s
    simp only [hcast', Fin.addCases_right, hcast]
  have key1 : WRT.traceBracket A r D oD (n := 0)
      (fun s => Fin.cast (zero_add k).symm (lab s)) (fun i => f (Fin.cast (zero_add k) i))
        (fun _ => 1) = 1 := by
    rw [key]
    refine (congrArg _ (funext fun s => ?_)).trans (LinkPoly.multiBracketAt_one A D)
    simp [WRT.bandColor, WRT.twistFactor_zero]
  refine ⟨hr, hA, 0, ⟨L, fun i => f (Fin.cast (zero_add k) i)⟩, T, id, D, oD, _, hfr,
    ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
    fun j s w _ => ?_, hm, ?_, ?_⟩
  · rw [id, hT, hcast]
  · rw [key1]
    exact isUnit_one
  · rw [key1, key, mul_one]

/-- A ring homomorphism carries the coloured bracket of a framed diagram to the coloured bracket. -/
theorem map_colouredBracket {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Rˣ)
    (D : Diagram.PD) (n : D.Component → ℕ) (m : D.Component → ℤ) :
    φ (LinkPoly.multiBracketAt A D fun s => WRT.bandColor A (n s) (m s)) =
      LinkPoly.multiBracketAt (Units.map (φ : R →* S) A) D
        fun s => WRT.bandColor (Units.map (φ : R →* S) A) (n s) (m s) := by
  rw [LinkPoly.map_multiBracketAt]
  congr 1
  funext s
  rw [WRT.bandColor, WRT.bandColor, Polynomial.map_mul, map_C, Chebyshev.map_S,
    WRT.map_twistFactor φ]

/-- **The polynomial in the 3-sphere.**  A coloured banded link of the 3-sphere has exactly one
polynomial `P_L`, the coloured Kauffman bracket of any diagram of the link.  The colour of a
component takes up the difference between the framing of its band and that of the diagram. -/
theorem isLinkPolynomial_sphere_iff {k : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {TK : Knot.Tube K}
    {D : Diagram.PD} {oD : D.Orientation} {lab : D.Component → Fin k}
    (hD : WRT.IsMatchedDiagram D oD K lab) {c : Fin k → ℕ} {P : LaurentPolynomial ℤ} :
    IsLinkPolynomial (Manifold.sphereOrientation 3) TK c P ↔
      P = LinkPoly.multiBracket D fun s => WRT.bandColor (LaurentPolynomial.isUnit_T 1).unit
        (c (lab s)) ((TK.corePair (lab s)).sphereLinkingNumber 0 1 - D.linking oD s s) := by
  let f (j : Fin k) : ℤ := (TK.corePair j).sphereLinkingNumber 0 1
  suffices h : IsLinkPolynomial (Manifold.sphereOrientation 3) TK c
      (LinkPoly.multiBracket D fun s => WRT.bandColor (LaurentPolynomial.isUnit_T 1).unit
        (c (lab s)) (f (lab s) - D.linking oD s s)) from
    ⟨fun hP => isLinkPolynomial_unique hP h, fun hP => hP ▸ h⟩
  let W {R : Type} [CommRing R] (A : Rˣ) : R := LinkPoly.multiBracketAt A D fun s =>
    WRT.bandColor A (c (lab s)) (f (lab s) - D.linking oD s s)
  let u (p : ℕ) : (AdjoinRoot (cyclotomic (2 * p) ℚ))ˣ :=
    if hp : p ≠ 0 then Units.mkOfMulEqOne (AdjoinRoot.root _) (-AdjoinRoot.root _ ^ (p - 1)) (by
      rw [mul_neg, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hp),
        root_pow_eq_neg_one_rat p hp, neg_neg]) else 1
  have hu {p : ℕ} (hp : p ≠ 0) :
      ((u p : (AdjoinRoot (cyclotomic (2 * p) ℚ))ˣ) : AdjoinRoot (cyclotomic (2 * p) ℚ)) =
        AdjoinRoot.root _ := by
    simp only [u, dif_pos hp]
    rfl
  refine ⟨fun p => W (u p), fun r hr A hA => ?_, 0, fun _ _ => 0, 0, 1, fun i => i.elim0,
    fun p hp _ => ?_⟩
  · obtain rfl : A = u (2 * r) := Units.ext (hA.trans (hu (by omega)).symm)
    exact isColouredLinkTrace_sphere (by omega) (by rw [hA]; exact WRT.isRoot_cyclotomic_root r)
      hD c
  · have h1 : Units.map (toReal p : _ →* _) (u p) = rootUnit p := Units.ext <| by
      show toReal p (u p) = _
      rw [hu (by omega)]
      exact AdjoinRoot.map_root _ _ _ _
    let ε : LaurentPolynomial ℤ →+* AdjoinRoot (cyclotomic (2 * p) ℝ) :=
      LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p)
    have h2 : Units.map (ε : LaurentPolynomial ℤ →* _) (LaurentPolynomial.isUnit_T 1).unit =
        rootUnit p := Units.ext <| by
      show ε (LaurentPolynomial.T 1) = _
      exact (LaurentPolynomial.eval₂_T _ _ 1).trans (by rw [zpow_one])
    have h3 : toReal p (W (u p)) = W (rootUnit p) := by
      rw [map_colouredBracket, h1]
    have h4 : ε (LinkPoly.multiBracket D fun s =>
        WRT.bandColor (LaurentPolynomial.isUnit_T 1).unit (c (lab s))
          (f (lab s) - D.linking oD s s)) = W (rootUnit p) := by
      rw [LinkPoly.multiBracket, map_colouredBracket, h2]
    change coeffNorm p (toReal p (W (u p)) - ε _ - _) ≤ _
    rw [h3, h4, sub_self, zero_div]
    refine csInf_le ⟨0, ?_⟩ ⟨0, by simp [cyclicSum], by simp⟩
    rintro _ ⟨a, -, rfl⟩
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **The Kauffman bracket.**  If the bands lie flat in the plane of a diagram and have the usual
colour, the polynomial of the link is the Kauffman bracket of the diagram. -/
theorem isLinkPolynomial_sphere_two_iff {k : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {TK : Knot.Tube K}
    {D : Diagram.PD} {oD : D.Orientation} {lab : D.Component → Fin k}
    (hD : WRT.IsMatchedDiagram D oD K lab)
    (hf : ∀ s, (TK.corePair (lab s)).sphereLinkingNumber 0 1 = D.linking oD s s)
    {P : LaurentPolynomial ℤ} :
    IsLinkPolynomial (Manifold.sphereOrientation 3) TK (fun _ => 2) P ↔
      P = LinkPoly.kauffmanBracket D := by
  have h : (LinkPoly.multiBracket D fun s => WRT.bandColor (LaurentPolynomial.isUnit_T 1).unit 2
      ((TK.corePair (lab s)).sphereLinkingNumber 0 1 - D.linking oD s s)) =
        LinkPoly.kauffmanBracket D := by
    have h2 (s : D.Component) : WRT.bandColor (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit 2
        ((TK.corePair (lab s)).sphereLinkingNumber 0 1 - D.linking oD s s) = X ^ 1 := by
      rw [hf, sub_self, WRT.bandColor]
      norm_num
    rw [funext h2, LinkPoly.multiBracket, LinkPoly.multiBracketAt_monomial _ D fun _ => 1]
    exact LinkPoly.bracketAt_cable_one _ D
  rw [isLinkPolynomial_sphere_iff hD, h]

end Checks.CyclicExpansion
