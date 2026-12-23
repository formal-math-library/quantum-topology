/-
The minus differential of the diagram of a grid diagram is the differential of the grid complex.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.Grid.RectangleCount
import Canon.Lemmas.FloerAnalysis.Grid.TorusNice
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.Grid.Complex

/-!
# The minus differential of a grid

An empty rectangle from `x` to `y` avoids the points of `y` read as squares, so it avoids the
`O`s of some other grid diagram on the same torus, with the same marked points.  Hence the counts
in nice diagrams apply to every empty rectangle, whatever `O`s it contains, and, as the domains
of holomorphic discs are non-negative, the minus differential of the diagram of a grid diagram is
the differential of its grid complex (Manolescu, Ozsváth and Sarkar, Theorem 1.1; Manolescu,
Ozsváth, Szabó and Thurston, Section 2).

## Main results

* `FloerAnalysis.Grid.chain_tgt_eq_zero`: the squares of the final state avoid the rectangle.
* `FloerAnalysis.Grid.minusDifferential_single_apply`: the differential, given the counts.
* `FloerAnalysis.Grid.holdsForGenericPath_minusDifferential_eq`: the differential, generically.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer
open _root_.Grid (EmptyRectB State)
open scoped Manifold ContDiff

variable {n : ℕ}

/-- The squares up and to the right of the points of the final state of an empty rectangle lie
outside it. -/
theorem chain_tgt_eq_zero (r : EmptyRectB n) (i : Fin n) : r.rect.chain (i, r.tgt i) = 0 := by
  rw [_root_.Grid.RectB.chain, if_neg]
  rintro ⟨hi, hj⟩
  by_cases hl : i = r.rect.left
  · subst hl
    rw [r.tgt_left] at hj
    exact _root_.Grid.not_inArc_right hj
  by_cases hr : i = r.rect.right
  · subst hr
    exact _root_.Grid.not_inArc_right hi
  have hb : r.tgt i ≠ r.rect.bottom := fun e => hr (r.tgt.injective (e.trans r.tgt_right.symm))
  have hl' : (i : ℕ) ≠ r.rect.left := fun e => hl (Fin.ext e)
  have hb' : (r.tgt i : ℕ) ≠ r.rect.bottom := fun e => hb (Fin.ext e)
  refine r.empty i ?_ ?_
  · simp only [_root_.Grid.InArc, _root_.Grid.InOpenArc, Fin.le_def, Fin.lt_def] at hi ⊢
    omega
  · rw [← r.agree i hl hr]
    simp only [_root_.Grid.InArc, _root_.Grid.InOpenArc, Fin.le_def, Fin.lt_def] at hj ⊢
    omega

/-- Every permutation gives the `O`s of some grid diagram. -/
theorem exists_diagram_O_eq (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    ∃ G : _root_.Grid.Diagram n, G.O = σ :=
  ⟨⟨σ, σ.trans (finRotate n), fun _ h => _root_.Grid.finRotate_ne_self hn h.symm⟩, rfl⟩

/-- A sum of monomials over the elements of a finite set, collected by their exponents. -/
theorem finsum_monomial_card {σ ι R : Type*} [CommSemiring R] [DecidableEq (σ →₀ ℕ)]
    (s : Finset ι) (g : ι → σ →₀ ℕ) :
    ∑ᶠ k : σ →₀ ℕ, MvPolynomial.monomial k ((s.filter fun i => g i = k).card : R) =
      ∑ i ∈ s, MvPolynomial.monomial (g i) 1 := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := s.image g) fun k hk => ?_,
    ← Finset.sum_fiberwise_of_maps_to (g := g) (t := s.image g) fun i hi =>
      Finset.mem_image_of_mem g hi]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, map_sum, Nat.cast_one]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  · by_contra hne
    refine hk ?_
    beta_reduce
    rw [Finset.filter_eq_empty_iff.2 fun i hi he =>
      hne (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, he⟩)), Finset.card_empty, Nat.cast_zero,
      map_zero]

/-- **The minus differential of a grid diagram is the differential of its grid complex**, for a
path for which the index formula holds, the classes with discs have non-negative chains and every
empty rectangle has an odd number of discs. -/
theorem minusDifferential_single_apply (G : _root_.Grid.Diagram n) (hn : 2 ≤ n)
    {J : ℝ → ∀ p : SymmetricProductSpace AngleTorus n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) p}
    (hindex : ∀ (x y : State n) (φ : GridClass n x y),
      (∃! μ : ℤ, IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ μ) ∧
        ∀ (μ : ℤ) (f : AngleTorus → ℤ),
          IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ μ →
          IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
            (μ : ℚ) = eulerMeasure (range ∘ horizontal n) (range ∘ vertical n) f +
              pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f
                (SymmetricProductSpace.mk (stateTuple n x)) +
              pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f
                (SymmetricProductSpace.mk (stateTuple n y)))
    (hnn : ∀ (x y : State n) (φ : GridClass n x y),
      (moduliSpace 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
        (torus (range ∘ vertical n)) _ _ φ).Nonempty →
      ∀ f, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f → ∀ p, 0 ≤ cellValue n f p)
    (hodd : ∀ (r : EmptyRectB n) (φ : GridClass n r.src r.tgt) (f : AngleTorus → ℤ),
      IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
      cellValue n f = r.rect.chain →
      IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 →
      Odd (⋃ (ψ : GridClass n r.src r.tgt)
          (_ : IsDomain (range ∘ horizontal n) (range ∘ vertical n) ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
          (torus (range ∘ vertical n)) _ _ ψ).ncard)
    (x y : State n) :
    minusDifferential (range ∘ horizontal n) (range ∘ vertical n) (whitePoint G) J
        (Finsupp.single (gridGenerators n x) 1) (gridGenerators n y) =
      G.gridDifferential (ZMod 2) (fun _ => 1) (Finsupp.single x 1) y := by
  classical
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ horizontal n) ∩
      torus.model SymmetricProductSpace.mk (range ∘ vertical n)) :=
    Finite.of_equiv _ (gridGenerators n)
  set R := Finset.univ.filter fun r : EmptyRectB n => r.src = x ∧ r.tgt = y with hR
  have hcount : ∀ k : Fin n →₀ ℕ,
      diskCount SymmetricProductSpace.mk (range ∘ horizontal n) (range ∘ vertical n) J
          (SymmetricProductSpace.mk (stateTuple n x)) (SymmetricProductSpace.mk (stateTuple n y))
          (fun φ => (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ horizontal n)
              (range ∘ vertical n) φ μ → μ = 1) ∧
            ∀ i m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ horizontal n)
              (range ∘ vertical n) (whitePoint G i) φ m ↔ m = k i) =
        ((R.filter fun r => G.oExponent r.rect = k).card : ZMod 2) := by
    intro k
    refine (diskCount_eq_card hn hindex (C := fun D => ∀ i, D (i, G.O i) = (k i : ℤ)) ?_ ?_
      ?_).trans ?_
    · intro φ f h1 hf
      refine ⟨fun h i => (((hf _ (squareCentre_notMem i (G.O i))) _).1 ((h.2 i _).2 rfl)).symm,
        fun h => ⟨fun μ hμ => (hindex x y φ).1.unique hμ h1, fun i m => ?_⟩⟩
      exact (hf _ (squareCentre_notMem i (G.O i)) m).trans (by rw [← h i]; rfl)
    · exact fun φ _ _ hne => hnn x y φ hne
    · rintro r rfl rfl -
      exact hodd r
    · rw [Finset.filter_filter]
      refine congrArg (fun s : Finset (EmptyRectB n) => (s.card : ZMod 2))
        (Finset.filter_congr fun r _ => ?_)
      rw [and_assoc, Finsupp.ext_iff]
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
      rw [G.oExponent_apply]
      rcases _root_.Grid.RectB.chain_eq_zero_or_eq_one r.rect (i, G.O i) with h | h <;>
        rw [h] <;> omega
  refine (MinusDifferential.single_apply (gridGenerators n x) (gridGenerators n y)).trans ?_
  refine (finsum_congr fun k => congrArg (MvPolynomial.monomial k) (hcount k)).trans ?_
  rw [finsum_monomial_card R fun r => G.oExponent r.rect,
    G.gridDifferential_of_two_eq_zero (ZMod 2) _ rfl,
    show (1 : MvPolynomial (Fin n) (ZMod 2)) = MvPolynomial.monomial 0 1 from rfl,
    G.differential_single_monomial, Finsupp.finsetSum_apply]
  simp only [Int.cast_one, Units.val_one, one_smul, zero_add, Finsupp.single_apply]
  rw [← Finset.sum_filter, Finset.filter_filter]

/-- **The minus differential of a grid diagram for a generic path.**  Given the index formula and
the counts in nice diagrams, for data with all centres of squares marked it is the differential of
the grid complex. -/
theorem holdsForGenericPath_minusDifferential_eq (G : _root_.Grid.Diagram n) (hn : n ≠ 0)
    (hindex : ∀ (D : PointedDiagram) (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (∃! μ : ℤ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) ∧
        (∃ f : D.Surface → ℤ, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) ∧
        ∀ (μ : ℤ) (f : D.Surface → ℤ),
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
          IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
            (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
              pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
              pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1)
    (hnice : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
      A.HoldsForGenericPath fun J => ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
          (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
              (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
                IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
            (¬ (D.genus = 2 ∧ D.k = 1) →
              Odd (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                (torus (range ∘ D.upper)) x.1 y.1 φ).ncard) ∧
            Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
                x.1 y.1) (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
              unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
          ((¬ ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
              (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
                IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
            moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 φ = ∅))
    (A : AnalyticData (torusDiagram G hn))
    (hA : ∀ i j : Fin n, squareCentre n i j ∈ (A.marked : Set AngleTorus)) :
    A.HoldsForGenericPath fun
      (J : ℝ → ∀ p : SymmetricProductSpace AngleTorus n,
        TangentSpace 𝓘(ℝ, Fin n → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) p) =>
      ∀ x y : State n,
        minusDifferential (range ∘ horizontal n) (range ∘ vertical n) (whitePoint G) J
            (Finsupp.single (gridGenerators n x) 1) (gridGenerators n y) =
          G.gridDifferential (ZMod 2) (fun _ => 1) (Finsupp.single x 1) y := by
  have hn2 : 2 ≤ n := by
    by_contra h
    obtain rfl : n = 1 := by omega
    exact G.O_ne_X 0 (Subsingleton.elim _ _)
  have hodd : ∀ r : EmptyRectB n, A.HoldsForGenericPath fun
      (J : ℝ → ∀ p : SymmetricProductSpace AngleTorus n,
        TangentSpace 𝓘(ℝ, Fin n → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) p) =>
      ∀ (φ : GridClass n r.src r.tgt) (f : AngleTorus → ℤ),
      IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
      cellValue n f = r.rect.chain →
      IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 →
      Odd (⋃ (ψ : GridClass n r.src r.tgt)
          (_ : IsDomain (range ∘ horizontal n) (range ∘ vertical n) ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
          (torus (range ∘ vertical n)) _ _ ψ).ncard := by
    intro r
    obtain ⟨G', hG'⟩ := exists_diagram_O_eq hn2 r.tgt
    let A' : AnalyticData (torusDiagram G' hn) :=
      { marked := A.marked
        nearDiagonal := A.nearDiagonal
        metric := A.metric
        isData := A.isData
        meetsEveryRegion := A.meetsEveryRegion
        disjoint_closure := A.disjoint_closure
        w_mem := fun i => hA i (G'.O i) }
    obtain ⟨t, ht, hd, hP⟩ := hnice _ A' (isNiceDiagram_torusDiagram G' hn)
    refine ⟨t, ht, hd, fun J hJ φ f hf hval h1 => ?_⟩
    have hw : IsWFree (range ∘ horizontal n) (range ∘ vertical n) (whitePoint G') φ :=
      (isWFree_whitePoint_iff G' hf).2 fun i => by rw [hval, hG']; exact chain_tgt_eq_zero r i
    exact ((hP J hJ (gridGenerators n r.src) (gridGenerators n r.tgt) φ hw h1).1 f hf
      (Or.inr (isEmptyPolygon_of_cellValue_eq_chain r hf hval))).2
  obtain ⟨t, ht, hd, hP⟩ := A.holdsForGenericPath_forall hodd
  refine ⟨t, ht, hd, fun J hJ x y => minusDifferential_single_apply G hn2
    (fun x y φ => ⟨(hindex (torusDiagram G hn) (gridGenerators n x) (gridGenerators n y) φ).1,
      (hindex (torusDiagram G hn) (gridGenerators n x) (gridGenerators n y) φ).2.2⟩)
    (fun x y φ hne f hf p => ?_) (hP J hJ) x y⟩
  obtain ⟨u, hu⟩ := hne
  obtain ⟨-, ⟨-, -, hdata⟩, -⟩ := A.exists_isNearlySymmetric
  have hB : MeetsEveryRegion (range ∘ horizontal n) (range ∘ vertical n)
      (A.marked : Set AngleTorus) := A.meetsEveryRegion
  -- the instances are given by hand, those of the surface of the diagram being the same
  -- only up to unfolding
  obtain ⟨g, hg, hg0⟩ := @exists_nonneg_isDomain AngleTorus inferInstance inferInstance
    inferInstance inferInstance _ _ _ _ _ _ _ _ _ _ isClosed_range_circles.1
    isClosed_range_circles.2 hB hdata.1 hdata.2.2.1 J.2.1.2.1 hu
  have hoff := squareCentre_notMem (n := n) p.1 p.2
  exact le_of_le_of_eq (hg0 _ hoff) (hg.eqOn hf hoff)

end FloerAnalysis.Grid
