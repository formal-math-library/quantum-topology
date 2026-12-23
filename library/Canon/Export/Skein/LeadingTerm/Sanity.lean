/-
Tests for crossing numbers with edges and for leading terms.
-/
import Canon.Export.Skein.LeadingTerm
import Canon.Export.Surface.NormalColouring.Sanity
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Surface.IdealTriangulation.OneTriangle
import Canon.Surface.IdealTriangulation.Sanity

/-!
# Tests for leading terms in the Chekhov–Fock algebra

A simple curve has with each edge as many crossings as parameters at which it is on the edge; the
horizontal chord of the square cut by a diagonal crosses the diagonal and the two vertical sides
once. Points on the sides of the ideal triangle are counted edge by edge. A unit multiple of a
monomial and the sum of a monomial with a lower one have leading terms; twice a monomial over the
integers and a sum of two incomparable monomials have none, and the exponent of a leading term is
unique.
-/

noncomputable section

namespace Export.LeadingTermSanity

open Skein Surface Surface.IdealTriangulation

section Crossings

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (Δ : IdealTriangulation S F E)

/-- The empty set crosses no edge. -/
theorem edgeCrossingNumbers_empty : edgeCrossingNumbers Δ ∅ = 0 := by
  funext e
  simp [edgeCrossingNumbers]

/-- Crossing numbers add up over disjoint curves that meet every edge finitely often. -/
theorem edgeCrossingNumbers_union {A B : Set S} (hA : ∀ e, (A ∩ Δ.edgeSet e).Finite)
    (hB : ∀ e, (B ∩ Δ.edgeSet e).Finite) (h : Disjoint A B) :
    edgeCrossingNumbers Δ (A ∪ B) = edgeCrossingNumbers Δ A + edgeCrossingNumbers Δ B := by
  funext e
  simp only [edgeCrossingNumbers, Pi.add_apply, Set.union_inter_distrib_right]
  rw [Set.ncard_union_eq (h.mono Set.inter_subset_left Set.inter_subset_left) (hA e) (hB e),
    Nat.cast_add]

/-- The crossing number of a simple curve with an edge is the number of the parameters at which the
curve is on the edge. -/
theorem edgeCrossingNumbers_image {γ : ℝ → S} {D : Set ℝ} (hγ : Set.InjOn γ D) (e : E) :
    edgeCrossingNumbers Δ (γ '' D) e = {t ∈ D | γ t ∈ Δ.edgeSet e}.ncard := by
  have h : γ '' D ∩ Δ.edgeSet e = γ '' {t ∈ D | γ t ∈ Δ.edgeSet e} := by
    ext x
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hx⟩
      exact ⟨t, ⟨ht, hx⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hx⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, hx⟩
  rw [edgeCrossingNumbers, h, (hγ.mono fun t ht => ht.1).ncard_image]

/-- A point of the edge `e` has crossing number one with `e` and none with the other edges. -/
theorem edgeCrossingNumbers_singleton [DecidableEq E] {e : E} {x : S} (hx : x ∈ Δ.edgeSet e) :
    edgeCrossingNumbers Δ {x} = Pi.single e 1 := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp [edgeCrossingNumbers, Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hx)]
  · have h0 : ({x} : Set S) ∩ Δ.edgeSet e' = ∅ :=
      Set.singleton_inter_eq_empty.2 fun hx' =>
        Set.disjoint_left.1 (IdealTriangulationSanity.edgeSet_disjoint Δ h) hx' hx
    simp [edgeCrossingNumbers, h0, h]

end Crossings

/-- In the square cut by a diagonal the horizontal chord crosses the diagonal and the two vertical
sides once, the horizontal sides not at all. -/
theorem edgeCrossingNumbers_chord :
    edgeCrossingNumbers square (NormalColouringSanity.chord '' Set.Icc 0 1) = ![1, 0, 1, 0, 1] := by
  funext e
  have h := NormalColouringSanity.isNormalColouring_chord.2 e
  simp only [Skein.HomotopicMulticurves.MarkedCurve.domain, Bool.false_eq_true, if_false,
    Set.iUnion_const] at h
  rw [edgeCrossingNumbers, h]
  fin_cases e <;> rfl

/-- Two points of one side of the triangle with free sides cross that side twice. -/
theorem oneTriangle_edgeCrossingNumbers_pair :
    ∃ x y : IdealRealization fun (_ : Unit) (k : Fin 3) => k,
      x ≠ y ∧ edgeCrossingNumbers oneTriangle {x, y} 0 = 2 := by
  have hm : (![1 / 4, 3 / 4, 0] : Fin 3 → ℝ) ∈ idealTriangle := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]; norm_num
    · fin_cases i <;> norm_num
  let g : IdealRealization (fun (_ : Unit) (k : Fin 3) => k) → idealTriangle :=
    Quot.lift (fun p => p.2) fun p q h => absurd h (not_sideGlued_triangleSide p q)
  let x := IdealRealization.mk (fun (_ : Unit) (k : Fin 3) => k) ()
    ⟨_, IdealTriangulationSanity.midpoint_mem⟩
  let y := IdealRealization.mk (fun (_ : Unit) (k : Fin 3) => k) () ⟨_, hm⟩
  have hxy : x ≠ y := fun h => by
    have := congrFun (congrArg (fun z => (g z : Fin 3 → ℝ)) h) 0
    norm_num [g, x, y, IdealRealization.mk] at this
  refine ⟨x, y, hxy, ?_⟩
  have hsub : ({x, y} : Set _) ⊆ oneTriangle.edgeSet 0 := by
    rintro z (rfl | rfl)
    · exact ⟨(), 0, _, rfl, rfl, rfl⟩
    · exact ⟨(), 0, _, rfl, rfl, rfl⟩
  rw [edgeCrossingNumbers, Set.inter_eq_left.2 hsub, Set.ncard_pair hxy]
  rfl

section Leading

variable {R : Type*} [CommRing R] {F E : Type*} [Fintype F] (v : Rˣ) (side : F → Fin 3 → E)

/-- A unit multiple of a monomial has that monomial as leading term. -/
theorem smul_monomial_hasLeadingTerm (c : Rˣ) (a : E → ℤ) :
    HasInvertibleLeadingTerm v side ((c : R) • ChekhovFock.monomial v side a) a := by
  classical
  refine ⟨Finsupp.single a (c : R), by simp, by simp, fun b hb => ?_⟩
  rw [Finsupp.single_apply] at hb
  split_ifs at hb with h
  · exact h.ge
  · exact absurd rfl hb

/-- A monomial plus any multiple of a lower one has the higher one as leading term. -/
theorem monomial_add_lower (c : R) {a b : E → ℤ} (hle : b ≤ a) (hne : b ≠ a) :
    HasInvertibleLeadingTerm v side
      (ChekhovFock.monomial v side a + c • ChekhovFock.monomial v side b) a := by
  classical
  refine ⟨Finsupp.single a 1 + Finsupp.single b c, ?_, ?_, fun d hd => ?_⟩
  · rw [← Finsupp.linearCombination_apply, map_add]
    simp
  · simp [hne]
  · by_contra hda
    have h1 : d ≠ a := fun h => hda h.le
    have h2 : d ≠ b := fun h => hda (h ▸ hle)
    simp [h1.symm, h2.symm] at hd

/-- The exponent of an invertible leading term is unique. -/
theorem exponent_unique [Nontrivial R] {x : ChekhovFock R v side} {a b : E → ℤ}
    (ha : HasInvertibleLeadingTerm v side x a) (hb : HasInvertibleLeadingTerm v side x b) :
    a = b := by
  obtain ⟨r, hr, hra, hr'⟩ := ha
  obtain ⟨s, hs, hsb, hs'⟩ := hb
  have h : r = s := ChekhovFock.linearIndependent_monomial v side
    (by simpa only [Finsupp.linearCombination_apply] using hr.symm.trans hs)
  subst h
  exact le_antisymm (hs' a hra.ne_zero) (hr' b hsb.ne_zero)

end Leading

/-- Over the integers twice the unit of the triangle algebra has no invertible leading term. -/
theorem two_not_hasLeadingTerm (a : Fin 3 → ℤ) :
    ¬ HasInvertibleLeadingTerm (1 : ℤˣ) (fun (_ : Unit) (k : Fin 3) => k)
        ((2 : ℤ) • ChekhovFock.monomial (1 : ℤˣ) (fun (_ : Unit) (k : Fin 3) => k) 0) a := by
  rintro ⟨r, hr, hu, -⟩
  have h : r = Finsupp.single 0 2 :=
    ChekhovFock.linearIndependent_monomial (1 : ℤˣ) (fun (_ : Unit) (k : Fin 3) => k)
      (by rw [Finsupp.linearCombination_apply, ← hr, Finsupp.linearCombination_single]; rfl)
  subst h
  rw [Finsupp.single_apply] at hu
  split_ifs at hu <;> simp [Int.isUnit_iff] at hu

/-- The sum of the generators of two different sides of the triangle has no leading term: neither
exponent is at most the other. -/
theorem incomparable_not_hasLeadingTerm (a : Fin 3 → ℤ) :
    ¬ HasInvertibleLeadingTerm (1 : ℤˣ) (fun (_ : Unit) (k : Fin 3) => k)
        (ChekhovFock.monomial (1 : ℤˣ) (fun (_ : Unit) (k : Fin 3) => k) ![1, 0, 0] +
          ChekhovFock.monomial (1 : ℤˣ) (fun (_ : Unit) (k : Fin 3) => k) ![0, 1, 0]) a := by
  rintro ⟨r, hr, hu, hle⟩
  have h : r = Finsupp.single ![1, 0, 0] 1 + Finsupp.single ![0, 1, 0] 1 :=
    ChekhovFock.linearIndependent_monomial (1 : ℤˣ) (fun (_ : Unit) (k : Fin 3) => k)
      (by
        rw [Finsupp.linearCombination_apply, ← hr, map_add, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single]
        exact (congrArg₂ (· + ·) (one_smul ℤ _) (one_smul ℤ _)).symm)
  subst h
  have hne : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 1, 0] := fun h => by simpa using congrFun h 0
  have h1 := hle ![1, 0, 0] (by simp) 0
  have h2 := hle ![0, 1, 0] (by simp) 1
  have h3 : a = ![1, 0, 0] ∨ a = ![0, 1, 0] := by
    by_contra h
    push Not at h
    simp [h.1.symm, h.2.symm] at hu
  rcases h3 with rfl | rfl
  · simp at h2
  · simp at h1

end Export.LeadingTermSanity

end
