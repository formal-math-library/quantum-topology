/-
A reduced subscheme of a product of two Grassmannians is smooth when its complex points are a
nonsingular variety.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.PairCharts
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.PairScheme
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.PairSlice
import Canon.Lemmas.AlgebraicGeometry.SmoothAffineCharts

/-!
# Nonsingular varieties in a product of two Grassmannians as smooth schemes

The complex points of the product of two Grassmannian schemes are the pairs of subspaces.  In a
chart, an affine space, the point with the coordinates `x` is the pair of the kernels of the two
matrices with these entries.  So a reduced closed subscheme of the product is smooth over `ℂ`
exactly when the set of its complex points is nonsingular in the sense of
`Module.Grassmannian.IsNonsingularPair`.

## Main results

* `Module.Grassmannian.pairPoint_eq_comp_pairChart`: the complex points of a chart.
* `Module.Grassmannian.isNonsingularPair_iff_smooth_comp`: nonsingular varieties are smooth schemes.
-/

open AlgebraicGeometry CategoryTheory Limits MvPolynomial FurtherNotions.WeightFiltration
open _root_.Grassmannian (ChartVariables normalMatrix affineChart pairChart)

noncomputable section

namespace Module.Grassmannian

variable {n a b : ℕ}

/-- The complex point of a subspace is that of any matrix of which it is the kernel. -/
theorem schemePoint_eq_chartPoint {W : Grassmannian ℂ (Fin n → ℂ) a}
    {M : Matrix (Fin a) (Fin n) ℂ} {I : Fin a → Fin n} (h : IsUnit (M.submatrix id I).det)
    (hW : W.toSubmodule = LinearMap.ker M.mulVecLin) :
    schemePoint W = _root_.Grassmannian.chartPoint M I h := by
  have h1 := _root_.Grassmannian.classifies_pointsEquiv (k := ℂ)
    ((_root_.Grassmannian.pointsEquiv ℂ (Fin n) a ℂ).symm
      (_root_.Grassmannian.grassmannianEquiv a W))
  rw [Equiv.apply_symm_apply] at h1
  have h2 := h1 ℂ M I h ⟨⟨I, h⟩, (_root_.Grassmannian.extendSubmodule_self _).trans hW⟩
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (Spec.map_id _).symm).trans h2)

/-- A matrix is a coframe of its kernel. -/
theorem toSubmodule_eq_ker_of_isCoframe {W : Grassmannian ℂ (Fin n → ℂ) a} {A : Fin a → Fin n → ℂ}
    (hW : W.IsCoframe (rowForm A)) : W.toSubmodule = LinearMap.ker (Matrix.of A).mulVecLin := by
  rw [← hW]
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  exact forall_congr' fun i => Iff.of_eq (congrArg (· = 0) (by
    simp [rowForm, Matrix.mulVec, dotProduct]))

/-- The complex point of a subspace with the coordinates `x` in a chart. -/
theorem schemePoint_eq_comp_affineChart {I : Fin a → Fin n} (hI : Function.Injective I)
    {x : ChartVariables I → ℂ} {W : Grassmannian ℂ (Fin n → ℂ) a}
    (hW : W.IsCoframe (rowForm (normalRows I x))) :
    schemePoint W = Spec.map (CommRingCat.ofHom (aeval x).toRingHom) ≫ affineChart ℂ hI := by
  have h : IsUnit (((normalMatrix ℂ I).map (aeval x)).submatrix id I).det := by
    rw [Matrix.submatrix_map, _root_.Grassmannian.normalMatrix_submatrix hI,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one]
    exact isUnit_one
  refine (schemePoint_eq_chartPoint h ((toSubmodule_eq_ker_of_isCoframe hW).trans ?_)).trans
    (_root_.Grassmannian.point_map (aeval x) _ _ _ _).symm
  rfl

/-- A point of a chart of the product is a pair of points of the two charts. -/
theorem lift_eq_comp_pairChart {I : Fin a → Fin n} {J : Fin b → Fin n}
    (hI : Function.Injective I) (hJ : Function.Injective J)
    (x : ChartVariables I ⊕ ChartVariables J → ℂ)
    {p : Spec (.of ℂ) ⟶ _root_.Grassmannian.scheme ℂ (Fin n) a}
    {q : Spec (.of ℂ) ⟶ _root_.Grassmannian.scheme ℂ (Fin n) b}
    (hp : p = Spec.map (CommRingCat.ofHom (aeval (x ∘ Sum.inl)).toRingHom) ≫ affineChart ℂ hI)
    (hq : q = Spec.map (CommRingCat.ofHom (aeval (x ∘ Sum.inr)).toRingHom) ≫ affineChart ℂ hJ)
    (h : p ≫ _root_.Grassmannian.toBase ℂ (Fin n) a = q ≫ _root_.Grassmannian.toBase ℂ (Fin n) b) :
    pullback.lift p q h =
      Spec.map (CommRingCat.ofHom (aeval x).toRingHom) ≫ pairChart ℂ hI hJ := by
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst, Category.assoc, pairChart, pullback.lift_fst, hp, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp]
    congr 3
    ext p
    all_goals simp
  · rw [pullback.lift_snd, Category.assoc, pairChart, pullback.lift_snd, hq, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp]
    congr 3
    ext p
    all_goals simp

/-- The complex point of a pair with the coordinates `x` in a chart. -/
theorem pairPoint_eq_comp_pairChart {I : Fin a → Fin n} {J : Fin b → Fin n}
    (hI : Function.Injective I) (hJ : Function.Injective J)
    {x : ChartVariables I ⊕ ChartVariables J → ℂ}
    {W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
    (h₁ : W.1.IsCoframe (rowForm (normalRows I (x ∘ Sum.inl))))
    (h₂ : W.2.IsCoframe (rowForm (normalRows J (x ∘ Sum.inr)))) :
    pairPoint W = Spec.map (CommRingCat.ofHom (aeval x).toRingHom) ≫ pairChart ℂ hI hJ :=
  lift_eq_comp_pairChart hI hJ x (schemePoint_eq_comp_affineChart hI h₁)
    (schemePoint_eq_comp_affineChart hJ h₂) _

/-- A point with values in a field lies in a closed subscheme exactly when its image does. -/
theorem exists_comp_eq_iff_mem_range {K : Type} [Field K] {X Z : Scheme.{0}} (i : Z ⟶ X)
    [IsClosedImmersion i] (p : Spec (.of K) ⟶ X) (t : Spec (.of K)) :
    (∃ y, y ≫ i = p) ↔ p t ∈ Set.range i := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y t, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · have hs : Surjective (pullback.snd i p) := ⟨Set.range_eq_univ.1 <| by
      rw [Scheme.Pullback.range_snd]
      exact Set.eq_univ_of_forall fun s => by rwa [Set.mem_preimage, Subsingleton.elim s t]⟩
    have : IsIso (pullback.snd i p) := isIso_of_isClosedImmersion_of_surjective _
    exact ⟨inv (pullback.snd i p) ≫ pullback.fst i p, by
      rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

variable {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- The slice of `S` in a chart consists of the complex points there of a closed subscheme whose
complex points are `S`. -/
theorem mem_pairSlice_iff_mem_range {Y : Scheme.{0}} (i : Y ⟶ (pairScheme n a b).left)
    [IsClosedImmersion i] (hi : ∀ W, W ∈ S ↔ ∃ y, y ≫ i = pairPoint W) {I : Fin a → Fin n}
    {J : Fin b → Fin n} (hI : Function.Injective I) (hJ : Function.Injective J)
    (x : ChartVariables I ⊕ ChartVariables J → ℂ) :
    x ∈ pairSlice S I J ↔ pairChart ℂ hI hJ (pointToPoint (k := ℂ) x) ∈ Set.range i := by
  obtain ⟨W₁, h₁⟩ := FurtherTheory.exists_isCoframe_of_pluckerCoord_ne_zero
    (pluckerCoord_normalRows hI (x ∘ Sum.inl))
  obtain ⟨W₂, h₂⟩ := FurtherTheory.exists_isCoframe_of_pluckerCoord_ne_zero
    (pluckerCoord_normalRows hJ (x ∘ Sum.inr))
  have hW : x ∈ pairSlice S I J ↔ (W₁, W₂) ∈ S := by
    refine ⟨?_, fun h => ⟨_, h, h₁, h₂⟩⟩
    rintro ⟨W, hW, h₁', h₂'⟩
    rwa [← Grassmannian.ext (h₁'.symm.trans h₁), ← Grassmannian.ext (h₂'.symm.trans h₂)]
  let t : Spec (.of ℂ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  have ht : Spec.map (CommRingCat.ofHom (aeval x).toRingHom) t = pointToPoint (k := ℂ) x :=
    PrimeSpectrum.ext (Ideal.ext fun p => (mem_vanishingIdeal_singleton_iff x p).symm)
  rw [hW, hi, exists_comp_eq_iff_mem_range i _ t, pairPoint_eq_comp_pairChart hI hJ h₁ h₂, ← ht]
  rfl

/-- **Nonsingular sets of pairs are smooth schemes.**  A reduced closed subscheme of the product of
two Grassmannians is smooth over `ℂ` exactly when the set `S` of its complex points is
nonsingular. -/
theorem isNonsingularPair_iff_smooth_comp {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (i : Y ⟶ (pairScheme n a b).left) [IsClosedImmersion i]
    (hi : ∀ W, W ∈ S ↔ ∃ y, y ≫ i = pairPoint W) :
    IsNonsingularPair S ↔ Smooth (i ≫ (pairScheme n a b).hom) := by
  let c (j : {I : Fin a → Fin n // Function.Injective I} ×
      {J : Fin b → Fin n // Function.Injective J}) :
      Spec (.of (MvPolynomial (ChartVariables j.1.1 ⊕ ChartVariables j.2.1) ℂ)) ⟶
        (pairScheme n a b).left := pairChart ℂ j.1.2 j.2.2
  have hc (j) : IsOpenImmersion (c j) := inferInstanceAs (IsOpenImmersion (pairChart ℂ j.1.2 j.2.2))
  rw [isNonsingularPair_iff_pairSlice,
    smooth_comp_iff_forall_isSubmanifoldAt (pairScheme n a b).hom i _ c
      (fun j => _root_.Grassmannian.pairChart_toBase ℂ j.1.2 j.2.2) (fun x => by
        obtain ⟨I, J, hI, hJ, h⟩ := _root_.Grassmannian.exists_mem_range_pairChart ℂ x
        exact ⟨(⟨I, hI⟩, ⟨J, hJ⟩), h⟩) _
      fun j => mem_pairSlice_iff_mem_range i hi j.1.2 j.2.2]
  exact ⟨fun h c => h _ _ c.1.2 c.2.2, fun h I J hI hJ => h (⟨I, hI⟩, ⟨J, hJ⟩)⟩

end Module.Grassmannian
