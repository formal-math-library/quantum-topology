/-
Tests for formal series of framed links.
-/
import Canon.Lemmas.Geometry.SkeinCount.SeriesCoeff
import Canon.Lemmas.Homfly.FramedSkein.LinkingFunctional
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Skein.Kauffman.Unlink
import Canon.Lemmas.Skein.StackIsotopy
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests for formal series of framed links

* The framing variables are free invertible elements, one for each component.  A connected manifold
  has one variable `a`.
* A family of links, finitely many up to each degree, has one sum, so the curves of one class have
  a count.
* The scalars `z^j a_i^k` shift the degrees and multiply the coefficients, and the framing variables
  of two components are different.
* In three-space there are series with negative powers of `z`, without bound above, with all powers
  of `a` and with infinitely many links, but none without bound below.
* Isotopic links have one series.  In three-space the linking numbers and the framings change it.
-/

namespace SkeinsOnBranes.SeriesSpaceTest

noncomputable section

open scoped Manifold ContDiff
open Skein Homfly KauffmanSphere.Unlink Skein.HopfTriple

section FramingRing

/-- The **universal property**: there are invertible elements `a_j`, one for each component of `M`,
such that the ring homomorphisms to a commutative ring are given by the images of the `a_j`, which
are any invertible elements. -/
theorem existsUnique_ringHom (M : Type) [TopologicalSpace M] :
    ∃ a : ConnectedComponents M → (FramingRing M)ˣ, ∀ (S : Type) [CommRing S]
      (t : ConnectedComponents M → Sˣ), ∃! f : FramingRing M →+* S, ∀ j, f (a j) = t j := by
  let A (j : ConnectedComponents M) : Multiplicative ℤ →* FramingRing M :=
    (AddMonoidAlgebra.of ℤ (ConnectedComponents M →₀ ℤ)).comp
      (AddMonoidHom.toMultiplicative (Finsupp.singleAddHom j))
  refine ⟨fun j => (A j).toHomUnits (.ofAdd 1), fun S _ t =>
    ⟨(AddMonoidAlgebra.lift ℤ S (ConnectedComponents M →₀ ℤ) ((Units.coeHom S).comp
      (AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom fun j =>
        zmultiplesHom _ (Additive.ofMul (t j)))))).toRingHom, fun j => ?_, fun f hf => ?_⟩⟩
  · refine (AddMonoidAlgebra.lift_single ..).trans ((one_smul _ _).trans ?_)
    simp
  · refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (Finsupp.mulHom_ext' fun j =>
      MonoidHom.ext_mint ((hf j).trans ?_))
    refine Eq.symm ((AddMonoidAlgebra.lift_single ..).trans ((one_smul _ _).trans ?_))
    simp

/-- For a connected manifold the framing variables are one variable `a`. -/
theorem exists_ringEquiv (M : Type*) [TopologicalSpace M] [ConnectedSpace M] :
    ∃ e : FramingRing M ≃+* LaurentPolynomial ℤ, ∀ (p : M) (k : ℤ),
      e (.single (.single p k) 1) = LaurentPolynomial.T k := by
  refine ⟨(AddMonoidAlgebra.domCongr ℤ ℤ (Finsupp.uniqueAddEquiv
    (Classical.arbitrary M : ConnectedComponents M))).toRingEquiv, fun p k => ?_⟩
  refine (AddMonoidAlgebra.domCongr_single (R := ℤ) _ _ _).trans ?_
  rw [Subsingleton.elim (p : ConnectedComponents M) (Classical.arbitrary M : M)]
  exact congrArg (AddMonoidAlgebra.single · 1) Finsupp.single_eq_same

end FramingRing

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- Every sequence which vanishes below some degree is a series. -/
theorem exists_of_bddBelow (x : ℤ → OrientedLinkClass IM M →₀ FramingRing M) {n₀ : ℤ}
    (h : ∀ n < n₀, x n = 0) : ∃ f : SeriesSpace IM M, ∀ n, f.coeff n = x n :=
  ⟨show seriesSubgroup IM M from ⟨x, n₀, h⟩, fun _ => rfl⟩

/-- Two series with the same coefficients are one series. -/
theorem coeff_injective {f g : SeriesSpace IM M} (h : ∀ n, f.coeff n = g.coeff n) : f = g :=
  Subtype.ext (funext h)

/-- The coefficients of a series vanish below some degree. -/
theorem exists_coeff_eq_zero (f : SeriesSpace IM M) : ∃ n₀ : ℤ, ∀ n < n₀, f.coeff n = 0 :=
  f.2

/-- Series are added degree by degree. -/
theorem coeff_add (f g : SeriesSpace IM M) (n : ℤ) : (f + g).coeff n = f.coeff n + g.coeff n :=
  rfl

/-- A monomial `x z^j` multiplies the coefficients by `x` and moves them up by `j`. -/
theorem coeff_single_smul (j n : ℤ) (x : FramingRing M) (f : SeriesSpace IM M) :
    ((HahnSeries.single j x : LaurentSeries (FramingRing M)) • f).coeff n = x • f.coeff (n - j) :=
  SeriesSpace.coeff_single_smul j n x f

/-- Links `l u` with weights `w u` and vectors `e u` of exponents of the framing variables in
degrees `d u`, finitely many up to each degree, have exactly one sum `∑ w z^d a^e l`. -/
theorem existsUnique_sum {U : Type*} {d : U → ℤ} (h : ∀ N, {u | d u ≤ N}.Finite) (w : U → ℤ)
    (e : U → ConnectedComponents M →₀ ℤ) (l : U → OrientedLinkClass IM M) :
    ∃! f : SeriesSpace IM M, ∀ n, f.coeff n =
      ∑ᶠ (u) (_ : d u = n), Finsupp.single (l u) (.single (e u) (w u)) := by
  obtain ⟨m, hm⟩ := ((h 0).image d).bddBelow
  suffices h : ∃ f : SeriesSpace IM M, ∀ n, f.coeff n =
      ∑ᶠ (u) (_ : d u = n), Finsupp.single (l u) (.single (e u) (w u)) from
    let ⟨f, hf⟩ := h
    ⟨f, hf, fun _ hg => coeff_injective fun n => (hg n).trans (hf n).symm⟩
  refine exists_of_bddBelow (n₀ := min m 0) _ fun n hn => ?_
  refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
  have : IsEmpty (d u = n) :=
    ⟨fun hu => absurd (hm ⟨u, show d u ≤ 0 by omega, rfl⟩) (by omega)⟩
  exact finsum_of_isEmpty _

/-- The framing variables `a_i` and `a_j` of two components give different series. -/
theorem framing_ne {p q : M} (h : (p : ConnectedComponents M) ≠ q) (c : OrientedLinkClass IM M)
    {f g : SeriesSpace IM M}
    (hf : f.coeff 0 = Finsupp.single c (.single (.single (p : ConnectedComponents M) 1) 1))
    (hg : g.coeff 0 = Finsupp.single c (.single (.single (q : ConnectedComponents M) 1) 1)) :
    f ≠ g := by
  rintro rfl
  have h1 := Finsupp.single_injective c (hf.symm.trans hg)
  have h2 := AddMonoidAlgebra.single_left_injective one_ne_zero h1
  exact h (Finsupp.single_left_injective one_ne_zero h2)

/-- A link which moves through links keeps its series, in whatever order its components are. -/
theorem eq_of_isotopy {n : ℕ} {b : ℝ → Fin n → ℝ × ℝ → M} (hb : ∀ u, IsBandFamily IM (b u))
    (h : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IM ∞ fun p : ℝ × ℝ × ℝ => b p.1 i p.2)
    (σ : Equiv.Perm (Fin n)) (hσ : IsBandFamily IM (b 1 ∘ σ)) {f g : SeriesSpace IM M}
    (hf : ∀ k, f.coeff k = if k = 0 then Finsupp.single (.mk (b 0) (hb 0)) 1 else 0)
    (hg : ∀ k, g.coeff k = if k = 0 then Finsupp.single (.mk (b 1 ∘ σ) hσ) 1 else 0) : f = g := by
  have : OrientedLinkClass.mk (b 0) (hb 0) = OrientedLinkClass.mk (b 1 ∘ σ) hσ :=
    Quotient.sound (.rel _ _ ⟨b, σ.symm, fun _ => 1, h, fun u _ => hb u, fun _ => abs_one, rfl,
      fun i s t => by simp⟩)
  exact coeff_injective fun k => by rw [hf, hg, this]

end General

/-- In three-space the empty link in every nonnegative degree is a series. -/
theorem space_exists_geometric :
    ∃ f : SeriesSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      ∀ n : ℤ, f.coeff n = if 0 ≤ n then Finsupp.single (OrientedLinkClass.mk
        (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (IsBandFamily.of_fin_zero _)) 1 else 0 :=
  exists_of_bddBelow _ (n₀ := 0) fun _ hn => if_neg (not_le.2 hn)

/-- In three-space the empty link in degree `-1` is a series. -/
theorem space_exists_negative_power :
    ∃ f : SeriesSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      ∀ n : ℤ, f.coeff n = if n = -1 then Finsupp.single (OrientedLinkClass.mk
        (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (IsBandFamily.of_fin_zero _)) 1 else 0 :=
  exists_of_bddBelow _ (n₀ := -1) fun _ hn => if_neg (ne_of_lt hn)

/-- In three-space no series has the empty link in every negative degree. -/
theorem space_not_exists_unbounded_below :
    ¬ ∃ f : SeriesSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      ∀ n : ℤ, n < 0 → f.coeff n = Finsupp.single (OrientedLinkClass.mk
        (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (IsBandFamily.of_fin_zero _)) 1 := by
  rintro ⟨f, hf⟩
  obtain ⟨n₀, h⟩ := exists_coeff_eq_zero f
  have h1 := hf (min (n₀ - 1) (-1)) (by omega)
  rw [h _ (by omega)] at h1
  exact Finsupp.single_ne_zero.2 one_ne_zero h1.symm

/-- The unlink of `n` flat circles in three-space. -/
def unlink (n : ℕ) : OrientedLinkClass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  OrientedLinkClass.mk (flatBands n) (isBandFamily_flatBands n)

/-- The sum of `z^n` times the unlink of `n` circles is a series. -/
theorem space_exists_unlinks :
    ∃ f : SeriesSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      ∀ n : ℕ, f.coeff n = Finsupp.single (unlink n) 1 := by
  obtain ⟨f, hf⟩ := exists_of_bddBelow (n₀ := 0)
    (fun n : ℤ => if 0 ≤ n then Finsupp.single (unlink n.toNat) 1 else 0)
    fun _ hn => if_neg (not_le.2 hn)
  exact ⟨f, fun n => by simp [hf]⟩

/-- The sum of `z^n a^n` times a flat circle is a series. -/
theorem space_exists_framings :
    ∃ f : SeriesSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      ∀ n : ℕ, f.coeff n = Finsupp.single (unlink 1)
        (.single (.single (0 : EuclideanSpace ℝ (Fin 3)) n) 1) := by
  obtain ⟨f, hf⟩ := exists_of_bddBelow (n₀ := 0)
    (fun n : ℤ => if 0 ≤ n then Finsupp.single (unlink 1)
      (.single (.single (0 : EuclideanSpace ℝ (Fin 3)) n) 1) else 0)
    fun _ hn => if_neg (not_le.2 hn)
  exact ⟨f, fun n => by simp [hf]⟩

/-- The numbers of circles tell the unlinks apart. -/
theorem unlink_injective : Function.Injective unlink := by
  intro k l h
  have key : ∀ L L' : OrientedFramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)), L.Isotopic L' → L.1 = L'.1 := by
    intro L L' h
    induction h with
    | rel L L' h =>
      obtain ⟨-, σ, -⟩ := h
      simpa using Fintype.card_congr σ
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key _ _ (Quotient.exact h)

/-- The total linking number tells the series of two links in three-space apart. -/
theorem space_ne_of_linking {m n : ℕ} {b : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamily _ b) (hc : IsBandFamily _ c)
    (h : totalLinkingIntegral b ≠ totalLinkingIntegral c)
    {f g : SeriesSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hf : f.coeff 0 = Finsupp.single (.mk b hb) 1) (hg : g.coeff 0 = Finsupp.single (.mk c hc) 1) :
    f ≠ g := by
  rintro rfl
  exact h (totalLinkingIntegral_eq_of_isotopic (Quotient.exact
    (Finsupp.single_left_injective one_ne_zero (hf.symm.trans hg))))

/-- The two Hopf links in three-space have different series. -/
theorem space_hopf_links_ne
    {f g : SeriesSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hf : f.coeff 0 = Finsupp.single (.mk plusBands isBandFamily_plusBands) 1)
    (hg : g.coeff 0 = Finsupp.single (.mk ![minusBands 1, minusBands 0]
      isBandFamily_minusBands_swap) 1) : f ≠ g := by
  refine space_ne_of_linking _ _ (fun h => ?_) hf hg
  obtain ⟨φ, hφ, hp, hm, -, h₁, h₂, h₃, h₄, -⟩ := isFramedSkeinTriple_hopf
  have := totalLinkingIntegral_eq_add_of_crossing ⟨φ, hφ, hp, hm, h₁, h₂, h₃, h₄⟩
  linarith [Real.pi_pos]

/-- A full turn of the framing of a flat circle in three-space changes its series. -/
theorem space_framings_ne
    {f g : SeriesSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hf : f.coeff 0 = Finsupp.single (unlink 1) 1)
    (hg : g.coeff 0 = Finsupp.single (.mk (Function.update (flatBands 1) 0 (turnedBand 0))
      (isBandFamily_update_flatBands 1 0)) 1) : f ≠ g := by
  refine space_ne_of_linking (isBandFamily_flatBands 1) _ (fun h => ?_) hf hg
  have := (totalLinkingIntegral_flatBands 1).symm.trans
    (h.trans (totalLinkingIntegral_update_flatBands 1 0))
  linarith [Real.pi_pos]

/-- The series of the unlinks has infinitely many links. -/
theorem space_unlinks_infinite
    {f : SeriesSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hf : ∀ n : ℕ, f.coeff n = Finsupp.single (unlink n) 1) :
    {c | ∃ n, f.coeff n c ≠ 0}.Infinite := by
  refine (Set.infinite_range_of_injective unlink_injective).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨n, by rw [hf, Finsupp.single_eq_same]; exact one_ne_zero⟩

end

end SkeinsOnBranes.SeriesSpaceTest
