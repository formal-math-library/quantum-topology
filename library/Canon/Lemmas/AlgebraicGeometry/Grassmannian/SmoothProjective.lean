/-
Smooth projective varieties are the smooth closed subschemes of products of two Grassmannians.
-/
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ComplementaryLemmas.ReducedSubscheme
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.CoordinateRatio
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.Pairs

/-!
# Smooth projective varieties as schemes

The complex points of a closed subscheme of the product of two Grassmannians of `ℂ^n` form a Zariski
closed set of pairs of subspaces, and they determine the subscheme if it is reduced.  The smooth
projective varieties given by such sets are thus the smooth closed subschemes of these products.

## Main results

* `Module.Grassmannian.isZariskiClosedPair_of_comp`: the complex points of a closed subscheme form
  a Zariski closed set.
* `Module.Grassmannian.pairIdeal_eq_ker`: reduced closed subschemes are determined by their complex
  points.
* `Module.Grassmannian.SmoothProjectiveVariety.exists_iso_iff`: the schemes of smooth projective
  varieties.
-/

open AlgebraicGeometry CategoryTheory Limits MvPolynomial FurtherNotions.WeightFiltration Set
open _root_.Grassmannian (ChartVariables pairChart)

noncomputable section

namespace Module.Grassmannian

variable {n a b : ℕ}

/-- The coordinates of a subspace in a chart are quotients of Plücker coordinates. -/
theorem isQuotientAt_normalCoord {V : Type} [AddCommGroup V] [Module ℂ V] {D : ℕ}
    (B : Basis (Fin D) ℂ V) {I : Fin a → Fin D} {J : Fin b → Fin D}
    {W : Grassmannian ℂ V a × Grassmannian ℂ V b} (h₁ : W.1 ∈ normalSet B I)
    (h₂ : W.2 ∈ normalSet B J) (s : (Fin a × Fin D) ⊕ (Fin b × Fin D)) :
    IsQuotientAt id (fun W : Grassmannian ℂ V a × Grassmannian ℂ V b =>
      Sum.elim (normalCoord B I W.1) (normalCoord B J W.2) s) W := by
  rcases s with s | s
  · refine ⟨X (.inl (B ∘ I)) * X (.inl (Function.update (B ∘ I) s.1 (B s.2))),
      X (.inl (B ∘ I)) * X (.inl (B ∘ I)), fun φ ψ hφ _ => ?_, fun W φ ψ hφ _ => ?_⟩
    · simpa [pairCoord] using (mem_normalSet_iff hφ).1 h₁
    · have h := normalCoord_eq (B := B) (I := I) (show W.1.IsCoframe φ from hφ) s
      simp only [Sum.elim_inl, h, map_mul, eval_X, pairCoord]
      by_cases h : pluckerCoord φ (B ∘ I) = 0
      · simp [h]
      · field_simp
  · refine ⟨X (.inr (B ∘ J)) * X (.inr (Function.update (B ∘ J) s.1 (B s.2))),
      X (.inr (B ∘ J)) * X (.inr (B ∘ J)), fun φ ψ _ hψ => ?_, fun W φ ψ _ hψ => ?_⟩
    · simpa [pairCoord] using (mem_normalSet_iff hψ).1 h₂
    · have h := normalCoord_eq (B := B) (I := J) (show W.2.IsCoframe ψ from hψ) s
      simp only [Sum.elim_inr, h, map_mul, eval_X, pairCoord]
      by_cases h : pluckerCoord ψ (B ∘ J) = 0
      · simp [h]
      · field_simp

/-- Every complex point of the product of two Grassmannians is that of a pair of subspaces. -/
theorem exists_pairPoint_eq {p : Spec (.of ℂ) ⟶ (pairScheme n a b).left}
    (hp : p ≫ (pairScheme n a b).hom = 𝟙 _) : ∃ W, pairPoint W = p := by
  let t : Spec (.of ℂ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  obtain ⟨I, J, hI, hJ, h⟩ := _root_.Grassmannian.exists_mem_range_pairChart ℂ (p t)
  let c : Spec (.of (MvPolynomial (ChartVariables I ⊕ ChartVariables J) ℂ)) ⟶
    (pairScheme n a b).left := pairChart ℂ hI hJ
  have : IsOpenImmersion c := inferInstanceAs (IsOpenImmersion (pairChart ℂ hI hJ))
  obtain ⟨x, hx⟩ := exists_eq_map_aeval_comp (pairScheme n a b).hom c
    (_root_.Grassmannian.pairChart_toBase ℂ hI hJ) hp (by
      rintro _ ⟨s, rfl⟩
      rwa [Subsingleton.elim s t])
  obtain ⟨W₁, h₁⟩ := FurtherTheory.exists_isCoframe_of_pluckerCoord_ne_zero
    (pluckerCoord_normalRows hI (x ∘ Sum.inl))
  obtain ⟨W₂, h₂⟩ := FurtherTheory.exists_isCoframe_of_pluckerCoord_ne_zero
    (pluckerCoord_normalRows hJ (x ∘ Sum.inr))
  exact ⟨(W₁, W₂), (pairPoint_eq_comp_pairChart hI hJ (W := (W₁, W₂)) h₁ h₂).trans hx.symm⟩

variable {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
  {Y : Scheme.{0}} (i : Y ⟶ (pairScheme n a b).left) [IsClosedImmersion i]
  (hi : ∀ W, W ∈ S ↔ ∃ y, y ≫ i = pairPoint W)

include hi

/-- The complex points of a closed subscheme form a Zariski closed set. -/
theorem isZariskiClosedPair_of_comp : IsZariskiClosedPair S := by
  refine isZariskiClosedPair_of_separating fun W hW => ?_
  obtain ⟨I, hI, x, hx⟩ := exists_isCoframe_normalRows W.1
  obtain ⟨J, hJ, x', hx'⟩ := exists_isCoframe_normalRows W.2
  have hmem {W' : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
      {y : ChartVariables I ⊕ ChartVariables J → ℂ}
      (h₁ : W'.1.IsCoframe (rowForm (normalRows I (y ∘ Sum.inl))))
      (h₂ : W'.2.IsCoframe (rowForm (normalRows J (y ∘ Sum.inr)))) :
      W' ∈ S ↔ pairChart ℂ hI hJ (pointToPoint (k := ℂ) y) ∈ Set.range i := by
    rw [← mem_pairSlice_iff_mem_range i hi hI hJ]
    refine ⟨fun h => ⟨W', h, h₁, h₂⟩, ?_⟩
    rintro ⟨W'', h, h₁', h₂'⟩
    rwa [← Prod.ext (Grassmannian.ext (h₁'.symm.trans h₁)) (Grassmannian.ext (h₂'.symm.trans h₂))]
  obtain ⟨T, hT⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).1
    (i.isClosedEmbedding.isClosed_range.preimage (pairChart ℂ hI hJ).continuous)
  have hT' (y : ChartVariables I ⊕ ChartVariables J → ℂ) :
      pairChart ℂ hI hJ (pointToPoint (k := ℂ) y) ∈ Set.range i ↔ ∀ q ∈ T, eval y q = 0 :=
    (Set.ext_iff.1 hT _).trans (forall₂_congr fun q _ => mem_vanishingIdeal_singleton_iff y q)
  have hc {W' : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
      {y : ChartVariables I ⊕ ChartVariables J → ℂ}
      (h₁ : W'.1.IsCoframe (rowForm (normalRows I (y ∘ Sum.inl))))
      (h₂ : W'.2.IsCoframe (rowForm (normalRows J (y ∘ Sum.inr)))) :
      (fun s => Sum.elim (normalCoord (Pi.basisFun ℂ (Fin n)) I W'.1)
        (normalCoord (Pi.basisFun ℂ (Fin n)) J W'.2)
          (Sum.map (fun p => (p.1, p.2.1)) (fun p => (p.1, p.2.1)) s)) = y := by
    funext s
    rcases s with s | s
    · refine ((FurtherNotions.normalCoord_of_isCoframe hI h₁).2 _).trans ?_
      rw [normalRows, _root_.Grassmannian.normalMatrix_apply _ s.2.2, eval_X]
      rfl
    · refine ((FurtherNotions.normalCoord_of_isCoframe hJ h₂).2 _).trans ?_
      rw [normalRows, _root_.Grassmannian.normalMatrix_apply _ s.2.2, eval_X]
      rfl
  rw [hmem (y := Sum.elim x x') hx hx', hT'] at hW
  push Not at hW
  obtain ⟨q, hq, hqx⟩ := hW
  obtain ⟨P, Q, hQ, hP⟩ := isQuotientAt_eval (ι := id) (x := W) (fun s =>
    isQuotientAt_normalCoord (Pi.basisFun ℂ (Fin n)) (FurtherNotions.normalCoord_of_isCoframe hI hx).1
      (FurtherNotions.normalCoord_of_isCoframe hJ hx').1
        (Sum.map (fun p => (p.1, p.2.1)) (fun p => (p.1, p.2.1)) s)) q
  refine ⟨X (.inl (Pi.basisFun ℂ (Fin n) ∘ I)) * X (.inr (Pi.basisFun ℂ (Fin n) ∘ J)) * P,
    fun φ ψ hφ hψ => ?_, fun W' hW' φ ψ hφ hψ => ?_⟩
  · rw [map_mul, map_mul, eval_X, eval_X]
    refine mul_ne_zero (mul_ne_zero ((mem_normalSet_iff hφ).1
      (FurtherNotions.normalCoord_of_isCoframe hI hx).1) ((mem_normalSet_iff hψ).1
        (FurtherNotions.normalCoord_of_isCoframe hJ hx').1)) ?_
    rw [← hP W φ ψ hφ hψ]
    beta_reduce
    rw [hc (y := Sum.elim x x') hx hx']
    exact mul_ne_zero (hQ φ ψ hφ hψ) hqx
  · rw [map_mul, map_mul, eval_X, eval_X]
    change pluckerCoord φ _ * pluckerCoord ψ _ * _ = 0
    by_cases h₁ : pluckerCoord φ (Pi.basisFun ℂ (Fin n) ∘ I) = 0
    · simp [h₁]
    by_cases h₂ : pluckerCoord ψ (Pi.basisFun ℂ (Fin n) ∘ J) = 0
    · simp [h₂]
    obtain ⟨y, hy⟩ := FurtherNotions.exists_isCoframe_of_mem_normalSet hI ⟨φ, hφ, h₁⟩
    obtain ⟨y', hy'⟩ := FurtherNotions.exists_isCoframe_of_mem_normalSet hJ ⟨ψ, hψ, h₂⟩
    rw [← hP W' φ ψ hφ hψ]
    beta_reduce
    rw [hc (y := Sum.elim y y') hy hy',
      (hT' _).1 ((hmem (y := Sum.elim y y') hy hy').1 hW') q hq, mul_zero, mul_zero]

/-- The complex points of a closed subscheme are dense in it. -/
theorem closure_range_pairPoint :
    closure {z | ∃ p ∈ pairPoint '' S, z ∈ Set.range p} = Set.range i := by
  have hcl := i.isClosedEmbedding.isClosed_range
  let t : Spec (.of ℂ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  refine subset_antisymm (closure_minimal ?_ hcl) ?_
  · rintro _ ⟨_, ⟨W, hW, rfl⟩, s, rfl⟩
    exact (exists_comp_eq_iff_mem_range i _ s).1 ((hi W).1 hW)
  · have : JacobsonSpace (pairScheme n a b).left :=
      LocallyOfFiniteType.jacobsonSpace (pairScheme n a b).hom
    rw [← hcl.closure_eq, ← JacobsonSpace.closure_inter_closedPoints_eq_closure hcl.isLocallyClosed]
    refine closure_mono ?_
    rintro z ⟨hz, hz'⟩
    obtain ⟨W, hW⟩ := exists_pairPoint_eq (pointOfClosedPoint_comp (pairScheme n a b).hom z hz')
    have hWz : pairPoint W t = z := by
      rw [hW]
      exact pointOfClosedPoint_apply _ _ _ _
    exact ⟨_, ⟨W, (hi W).2 ((exists_comp_eq_iff_mem_range i _ t).2 (hWz ▸ hz)), rfl⟩, t, hWz⟩

/-- A reduced closed subscheme is determined by its complex points. -/
theorem pairIdeal_eq_ker [AlgebraicGeometry.IsReduced Y] : pairIdeal S = i.ker := by
  have h := closure_range_pairPoint i hi
  refine le_antisymm (ComplementaryLemmas.ReducedSubscheme.vanishingIdeal_le_ker i _ h.ge)
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.1 fun z hz => ?_)
  exact i.range_subset_ker_support (h.le hz)

omit hi

/-- **The smooth projective varieties** are the smooth closed subschemes of products of two
Grassmannians. -/
theorem SmoothProjectiveVariety.exists_iso_iff {Y : Over (Spec (.of ℂ))} :
    (∃ V : SmoothProjectiveVariety, Nonempty (Y ≅ reducedSubscheme V.points)) ↔
      Smooth Y.hom ∧ ∃ (n a b : ℕ) (i : Y ⟶ pairScheme n a b), IsClosedImmersion i.left := by
  let j {n a b : ℕ} (S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)) :
    reducedSubscheme S ⟶ pairScheme n a b := Over.homMk (pairIdeal S).subschemeι
  have hj {n a b : ℕ} (S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)) :
      IsClosedImmersion (j S).left := inferInstanceAs (IsClosedImmersion (pairIdeal S).subschemeι)
  constructor
  · rintro ⟨V, ⟨e⟩⟩
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    refine ⟨?_, V.dim, V.codimFst, V.codimSnd, e.hom ≫ j V.points, ?_⟩
    · rw [← Over.w e.hom]
      exact MorphismProperty.comp_mem @Smooth _ _ inferInstance
        ((isNonsingularPair_iff_smooth V.isZariskiClosed).1 V.isNonsingular)
    · exact inferInstanceAs (IsClosedImmersion (e.hom.left ≫ (j V.points).left))
  · rintro ⟨h, n, a, b, i, hi⟩
    have := isReduced_of_smooth Y.hom
    let S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b) :=
      {W | ∃ y, y ≫ i.left = pairPoint W}
    have hS (W) : W ∈ S ↔ ∃ y, y ≫ i.left = pairPoint W := Iff.rfl
    have hk : (j S).left.ker = i.left.ker :=
      (pairIdeal S).ker_subschemeι.trans (pairIdeal_eq_ker i.left hS)
    have := IsClosedImmersion.isIso_lift (j S).left i.left hk
    refine ⟨⟨n, a, b, S, isZariskiClosedPair_of_comp i.left hS,
      (isNonsingularPair_iff_smooth_comp i.left hS).2 (by rwa [Over.w i])⟩,
      ⟨Over.isoMk (asIso (IsClosedImmersion.lift (j S).left i.left hk.le)) ?_⟩⟩
    rw [asIso_hom, ← Over.w (j S), IsClosedImmersion.lift_fac_assoc, Over.w i]

end Module.Grassmannian
