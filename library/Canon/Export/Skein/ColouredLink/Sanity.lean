/-
Tests for coloured framed links.
-/
import Canon.Skein.ColoredKnot.Sanity
import Canon.Lemmas.Export.Skein.ColouredLink
import Canon.Lemmas.Skein.KinkBesideUnknot

/-!
# Tests for `Export.IsBandParametrisation` and `Export.colouredLink`

Monomial colours give cables, the value is linear in each colour, a constant family of colours
gives `Skein.thread` and a knot with a Chebyshev colour gives `Skein.coloredKnot`.  The value does
not depend on the numbering or on the parametrisation of the components, and maps that parametrise
no framed link give `0`.  In space the Kauffman bracket turns it into the multi-bracket of the
source: monomial colours give brackets of cables, the unknot evaluates its colour at `-(A² + A⁻²)`,
and on a link of two different components each colour belongs to its own one.
-/

namespace Export.ColouredLinkSanity

open scoped Manifold ContDiff
open Polynomial Skein Set

section Parametrisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : FramedLink I M}

/-- Every framed link has a parametrisation. -/
theorem exists_isBandParametrisation (L : FramedLink I M) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandParametrisation L b :=
  L.exists_bands

/-- The number of maps is the number of components of the link. -/
theorem card_eq_of_isBandParametrisation [T2Space M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (h : IsBandParametrisation L b) (h' : IsBandParametrisation L b') :
    n = n' :=
  (FramedLink.numComponents_eq h.1 h.2).symm.trans (FramedLink.numComponents_eq h'.1 h'.2)

/-- Constant maps parametrise no framed link. -/
theorem not_isBandParametrisation_const {n : ℕ} (x : Fin (n + 1) → M) :
    ¬ IsBandParametrisation L fun i _ => x i :=
  fun h => zero_ne_one (h.1.2.2.2.1 0 0 0 0 0 1 (by simp) (by simp) rfl).2.1

/-- A parametrisation of another link is none of `L`. -/
theorem eq_of_isBandParametrisation {L' : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (h : IsBandParametrisation L b) (h' : IsBandParametrisation L' b) : L = L' :=
  FramedLink.ext (h.2.trans h'.2.symm)

/-- The kink in space is parametrised by its band. -/
theorem isBandParametrisation_kink :
    IsBandParametrisation Skein.Kink.kink Skein.Kink.kinkBands :=
  ⟨Skein.Kink.isBandFamily_kinkBands, Skein.Kink.coe_kink_eq_bandSet⟩

end Parametrisation

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)
  {L : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- Monomial colours give the class of the cable with these multiplicities. -/
theorem colouredLink_X_pow (hb : IsBandParametrisation L b) (k : Fin n → ℕ) :
    colouredLink o A (fun i => (X : R[X]) ^ k i) b = SkeinModule.mk o R A (cable I b k) :=
  (colouredLink_eq_threadFamily o A _ hb.1).trans (ThreadingSanity.thread_X_pow o A k b)

/-- The colour `X` on every component gives the class of the link itself. -/
theorem colouredLink_X (hb : IsBandParametrisation L b) :
    colouredLink o A (fun _ => (X : R[X])) b = SkeinModule.mk o R A L :=
  (colouredLink_eq_threadFamily o A _ hb.1).trans (ThreadingSanity.thread_X o A hb.1 L hb.2)

/-- Constant colours give a multiple of the class of the empty link. -/
theorem colouredLink_C (hb : IsBandParametrisation L b) (c : Fin n → R) :
    colouredLink o A (fun i => C (c i)) b = (∏ i, c i) • SkeinModule.mk o R A ∅ :=
  (colouredLink_eq_threadFamily o A _ hb.1).trans (ThreadingSanity.thread_C o A c b)

/-- The coloured link with no component is the empty link. -/
theorem colouredLink_fin_zero (P : Fin 0 → R[X]) (b : Fin 0 → ℝ × ℝ → M) :
    colouredLink o A P b = SkeinModule.mk o R A ∅ :=
  (colouredLink_eq_threadFamily o A _ ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩).trans (ThreadingSanity.thread_fin_zero o A P b)

/-- Maps that parametrise no framed link give zero. -/
theorem colouredLink_eq_zero (hb : ∀ L : FramedLink I M, ¬ IsBandParametrisation L b)
    (P : Fin n → R[X]) : colouredLink o A P b = 0 :=
  if_neg fun h => hb ⟨bandSet b, n, b, h, rfl⟩ ⟨h, rfl⟩

/-- The element is additive in the colour of each component. -/
theorem colouredLink_update_add (P : Fin n → R[X]) (i : Fin n) (p q : R[X]) :
    colouredLink o A (Function.update P i (p + q)) b =
      colouredLink o A (Function.update P i p) b + colouredLink o A (Function.update P i q) b := by
  by_cases hb : IsBandFamily I b
  · simp only [colouredLink_eq_threadFamily o A _ hb]
    exact ThreadingSanity.thread_update_add o A P i p q b
  · simp [colouredLink, hb]

/-- The element is homogeneous in the colour of each component. -/
theorem colouredLink_update_smul (P : Fin n → R[X]) (i : Fin n) (c : R) (p : R[X]) :
    colouredLink o A (Function.update P i (c • p)) b =
      c • colouredLink o A (Function.update P i p) b := by
  by_cases hb : IsBandFamily I b
  · simp only [colouredLink_eq_threadFamily o A _ hb]
    exact ThreadingSanity.thread_update_smul o A P i c p b
  · simp [colouredLink, hb]

/-- One colour on all components is threading that polynomial along the link. -/
theorem colouredLink_const (hb : IsBandParametrisation L b) (p : R[X]) :
    colouredLink o A (fun _ => p) b = thread o A p b :=
  colouredLink_eq_threadFamily o A _ hb.1

/-- A knot coloured by the `i`-th Chebyshev polynomial of the second kind is the knot coloured
`i`. -/
theorem colouredLink_chebyshev (i : ℕ) {β : ℝ × ℝ → M}
    (hβ : IsBandParametrisation L fun _ : Fin 1 => β) :
    colouredLink o A (fun _ : Fin 1 => Chebyshev.S R i) (fun _ => β) = coloredKnot o A i β :=
  colouredLink_eq_threadFamily o A _ hβ.1

/-- Renumbering the components together with their colours changes nothing. -/
theorem colouredLink_reindex (hb : IsBandParametrisation L b) (P : Fin n → R[X])
    (σ : Equiv.Perm (Fin n)) :
    colouredLink o A (fun i => P (σ i)) (fun i => b (σ i)) = colouredLink o A P b := by
  rw [colouredLink_eq_threadFamily o A P hb.1,
    colouredLink_eq_threadFamily o A _ (hb.1.reindex σ.injective)]
  exact ThreadingSanity.thread_reindex o A P b σ

/-- The element depends on the framed link and the colours of its components alone: another
parametrisation gives the same element for matched colours. -/
theorem exists_equiv_colouredLink_eq (hb : IsBandParametrisation L b) {n' : ℕ}
    {b' : Fin n' → ℝ × ℝ → M} (hb' : IsBandParametrisation L b') :
    ∃ e : Fin n ≃ Fin n',
      (∀ i, b i '' (univ ×ˢ Icc (-1) 1) = b' (e i) '' (univ ×ˢ Icc (-1) 1)) ∧
        ∀ P : Fin n' → R[X], colouredLink o A P b' = colouredLink o A (fun i => P (e i)) b := by
  obtain ⟨e, he, h⟩ := ThreadingSanity.exists_equiv_thread_eq o A hb.1 hb'.1 (hb.2.symm.trans hb'.2)
  refine ⟨e, he, fun P => ?_⟩
  rw [colouredLink_eq_threadFamily o A _ hb.1, colouredLink_eq_threadFamily o A _ hb'.1]
  exact h P

/-- At `A ^ 3 = -1` the augmentation multiplies the values of the colours at `A + A⁻¹`. -/
theorem augmentation_colouredLink (hA : (A : R) ^ 3 = -1) (hb : IsBandParametrisation L b)
    (P : Fin n → R[X]) :
    SkeinModule.augmentation o R A hA (colouredLink o A P b) =
      ∏ i, (P i).eval ((A : R) + ((A⁻¹ : Rˣ) : R)) := by
  rw [colouredLink_eq_threadFamily o A _ hb.1]
  exact ThreadingSanity.augmentation_thread o A hA hb.1 P

end General

section Space

variable {R : Type*} [CommRing R] (A : Rˣ)
  {L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
  {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The notion of the source: in space, under the identification of the skein module with the
scalars by the bracket, monomial colours give the Kauffman bracket of the cable. -/
theorem bracketEquiv_colouredLink_X_pow (hb : IsBandParametrisation L b) (k : Fin n → ℕ) :
    SkeinModule.bracketEquiv A (colouredLink (Manifold.Orientation.euclidean 3) A
      (fun i => (X : R[X]) ^ k i) b) = (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b k).bracket A := by
  rw [colouredLink_X_pow _ A hb, SkeinModule.bracketEquiv_mk]

/-- The notion of the source: in space the scalar of a coloured framed link is the multi-bracket,
the multilinear extension of the Kauffman brackets of the cables. -/
theorem bracketEquiv_colouredLink (hb : IsBandParametrisation L b) (P : Fin n → R[X]) :
    SkeinModule.bracketEquiv A (colouredLink (Manifold.Orientation.euclidean 3) A P b) =
      ∑ k ∈ Fintype.piFinset fun i => (P i).support,
        (∏ i, (P i).coeff (k i)) * (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b k).bracket A := by
  rw [colouredLink_eq_threadFamily _ A P hb.1, threadFamily, map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_smul, SkeinModule.bracketEquiv_mk, smul_eq_mul]

/-- The bracket of the unknot with framing zero coloured by `P` is `P` at the value
`-(A² + A⁻²)` of a loop. -/
theorem bracketEquiv_colouredLink_flatUnknot (P : Fin 1 → R[X]) :
    SkeinModule.bracketEquiv A
      (colouredLink (Manifold.Orientation.euclidean 3) A P flatUnknotBand) =
        (P 0).eval (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) := by
  have h : threadFamily (Manifold.Orientation.euclidean 3) A P flatUnknotBand =
      (P 0).eval (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ :=
    threadSum_mk_cable_flatUnknotBand R A P
  rw [colouredLink_eq_threadFamily _ A P isBandFamily_flatUnknotBand, h, map_smul,
    SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty, smul_eq_mul, mul_one]

/-- The kink and a flat unknot high above it form a framed link with two components. -/
theorem exists_isBandParametrisation_kinkBesideUnknot :
    ∃ (h : ℝ) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      IsBandParametrisation L (kinkBesideUnknot h) :=
  exists_isBandFamily_kinkBesideUnknot.imp fun _ hb => ⟨⟨bandSet _, 2, _, hb, rfl⟩, hb, rfl⟩

/-- Each colour belongs to its own component: on the link of the kink and a flat unknot the
colours `X`, `1` give the bracket of the kink and the colours `1`, `X` that of the unknot. -/
theorem bracketEquiv_colouredLink_kinkBesideUnknot {h : ℝ}
    (hb : IsBandFamily (𝓡 3) (kinkBesideUnknot h)) :
    SkeinModule.bracketEquiv A
        (colouredLink (Manifold.Orientation.euclidean 3) A ![X, 1] (kinkBesideUnknot h)) =
      (A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) ∧
    SkeinModule.bracketEquiv A
        (colouredLink (Manifold.Orientation.euclidean 3) A ![1, X] (kinkBesideUnknot h)) =
      -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) := by
  have hL : IsBandParametrisation ⟨bandSet (kinkBesideUnknot h), 2, _, hb, rfl⟩
    (kinkBesideUnknot h) := ⟨hb, rfl⟩
  have e₁ : (![X, 1] : Fin 2 → R[X]) = fun i => X ^ (![1, 0] : Fin 2 → ℕ) i := by
    funext i; fin_cases i <;> simp
  have e₂ : (![1, X] : Fin 2 → R[X]) = fun i => X ^ (![0, 1] : Fin 2 → ℕ) i := by
    funext i; fin_cases i <;> simp
  constructor
  · rw [e₁, colouredLink_X_pow _ A hL, mk_cable_kinkBesideUnknot_left hb, map_smul,
      SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty, smul_eq_mul, mul_one]
  · rw [e₂, colouredLink_X_pow _ A hL, mk_cable_kinkBesideUnknot_right hb, map_smul,
      SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty, smul_eq_mul, mul_one]

end Space

section ThickenedPlane

open CableSanity

variable {R : Type*} [CommRing R]
  (o : Manifold.Orientation (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)) (A : Rˣ)

/-- Two copies of the first cylinder and none of the second: two sub-bands of the first. -/
theorem colouredLink_sq_one_cyl (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ))
    (hL : (L : Set ((ℝ × ℝ) × ℝ)) =
      {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧
        (x.2 ∈ Icc (-1 : ℝ) (-1 / 3) ∨ x.2 ∈ Icc (1 / 3 : ℝ) 1)}) :
    colouredLink o A (![X ^ 2, 1] : Fin 2 → R[X]) (cyl 2) = SkeinModule.mk o R A L :=
  (colouredLink_eq_threadFamily o A _ (isBandFamily_cyl 2)).trans
    (ThreadingSanity.thread_sq_one_cyl o A L hL)

/-- A coloured link can be non-zero: two cylinders coloured `X ^ 2 - 2` and `X + 3` at `A = -1`. -/
theorem colouredLink_cyl_ne_zero
    (o : Manifold.Orientation (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)) (A : ℤˣ) (hA : A = -1) :
    colouredLink o A (![X ^ 2 - C 2, X + C 3] : Fin 2 → ℤ[X]) (cyl 2) ≠ 0 :=
  (colouredLink_eq_threadFamily o A _ (isBandFamily_cyl 2)).trans_ne
    (ThreadingSanity.thread_cyl_ne_zero_of_neg_one o A hA)

end ThickenedPlane

end Export.ColouredLinkSanity
