/-
A variety in a product of two Grassmannians is nonsingular when its reduced scheme is smooth.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.PairPoints
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.Grassmannian.Coframe

/-!
# The reduced subscheme of a variety in a product of two Grassmannians

Every Zariski closed set of pairs of subspaces of `ℂ^n` consists of the complex points of a reduced
closed subscheme of the product of the two Grassmannian schemes.  The set is nonsingular exactly
when this subscheme is smooth over `ℂ`.

## Main definitions

* `Module.Grassmannian.reducedSubscheme S`: the reduced closed subscheme with the points `S`.

## Main results

* `Module.Grassmannian.exists_comp_eq_pairPoint_iff`: its complex points are the pairs in `S`.
* `Module.Grassmannian.isNonsingularPair_iff_smooth`: nonsingular varieties are smooth schemes.
-/

open AlgebraicGeometry CategoryTheory Limits MvPolynomial FurtherNotions.WeightFiltration
open _root_.Grassmannian (ChartVariables pairChart)

noncomputable section

namespace AlgebraicGeometry

variable {σ : Type}

/-- The image of the complex point with the coordinates `x`. -/
theorem map_aeval_apply (x : σ → ℂ) (t : Spec (.of ℂ)) :
    Spec.map (CommRingCat.ofHom (aeval x).toRingHom) t = pointToPoint (k := ℂ) x := by
  have ht : t = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
  rw [ht]
  exact PrimeSpectrum.ext (Ideal.ext fun p => (mem_vanishingIdeal_singleton_iff x p).symm)

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (c : Spec (.of (MvPolynomial σ ℂ)) ⟶ X)
  [IsOpenImmersion c]
  (hc : c ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial σ ℂ))))
include hc

/-- A complex point in a chart that is an affine space has coordinates. -/
theorem exists_eq_map_aeval_comp {p : Spec (.of ℂ) ⟶ X} (hp : p ≫ f = 𝟙 _)
    (h : Set.range p ⊆ Set.range c) :
    ∃ x, p = Spec.map (CommRingCat.ofHom (aeval x).toRingHom) ≫ c := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift c p h)
  have h1 : Spec.map φ ≫ c = p := hφ ▸ IsOpenImmersion.lift_fac c p h
  have h2 : CommRingCat.ofHom (algebraMap ℂ (MvPolynomial σ ℂ)) ≫ φ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, ← hc, ← Category.assoc, h1, hp]
  refine ⟨fun s => φ (MvPolynomial.X s), ?_⟩
  rw [← h1]
  congr 2
  ext s
  · simpa using congrArg (fun g => g.hom s) h2
  · simp

/-- Let `P` be a set of complex points of a scheme with a chart that is an affine space.  A function
of the chart that vanishes at the members of `P` vanishes at all complex points of their closure. -/
theorem eval_eq_zero_of_mem_closure {P : Set (Spec (.of ℂ) ⟶ X)} (hP : ∀ p ∈ P, p ≫ f = 𝟙 _)
    {x : σ → ℂ} (hx : c (pointToPoint (k := ℂ) x) ∈ closure {z | ∃ p ∈ P, z ∈ Set.range p})
    {q : MvPolynomial σ ℂ}
    (hq : ∀ y, Spec.map (CommRingCat.ofHom (aeval y).toRingHom) ≫ c ∈ P → eval y q = 0) :
    eval x q = 0 := by
  have hx' : pointToPoint (k := ℂ) x ∈ c ⁻¹' closure {z | ∃ p ∈ P, z ∈ Set.range p} := hx
  rw [c.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage c.continuous] at hx'
  refine (pointToPoint_mem_zeroLocus_iff (Ideal.span {q}) x).1 (closure_minimal ?_
    (PrimeSpectrum.isClosed_zeroLocus _) hx') q (Ideal.mem_span_singleton_self q)
  rintro z ⟨p, hp, t, ht⟩
  obtain ⟨y, rfl⟩ := exists_eq_map_aeval_comp f c hc (hP p hp) (by
    rintro _ ⟨t', rfl⟩
    exact ⟨z, ht.symm.trans (congrArg p (Subsingleton.elim t t'))⟩)
  rw [Scheme.Hom.comp_apply, map_aeval_apply] at ht
  rw [← c.isOpenEmbedding.injective ht]
  refine (pointToPoint_mem_zeroLocus_iff (Ideal.span {q}) y).2 fun r hr => ?_
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  rw [map_mul, aeval_eq_eval, hq y hp, mul_zero]

end AlgebraicGeometry

namespace Module.Grassmannian

variable {n a b : ℕ}

theorem schemePoint_injective : Function.Injective (schemePoint (n := n) (a := a)) :=
  fun _ _ h => (_root_.Grassmannian.grassmannianEquiv a).injective
    ((_root_.Grassmannian.pointsEquiv ℂ (Fin n) a ℂ).symm.injective (Subtype.ext h))

/-- Different pairs of subspaces give different points. -/
theorem pairPoint_injective : Function.Injective (pairPoint (n := n) (a := a) (b := b)) := by
  intro W W' h
  refine Prod.ext (schemePoint_injective ?_) (schemePoint_injective ?_)
  · exact (pullback.lift_fst _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) h).trans (pullback.lift_fst _ _ _))
  · exact (pullback.lift_snd _ _ _).symm.trans
      ((congrArg (· ≫ pullback.snd _ _) h).trans (pullback.lift_snd _ _ _))

/-- The point of a pair of subspaces is a point over `ℂ`. -/
theorem pairPoint_comp_hom (W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b) :
    pairPoint W ≫ (pairScheme n a b).hom = 𝟙 _ :=
  (pullback.lift_fst_assoc _ _ _ _).trans (schemePoint_comp_hom W.1)

/-- Every subspace has coordinates in some chart. -/
theorem exists_isCoframe_normalRows (W : Grassmannian ℂ (Fin n → ℂ) a) :
    ∃ I : Fin a → Fin n, Function.Injective I ∧ ∃ x, W.IsCoframe (rowForm (normalRows I x)) := by
  obtain ⟨φ, hφ⟩ := W.exists_isCoframe
  have hA : rowForm (fun i j => φ i (Pi.single j 1)) = φ :=
    funext fun i => LinearMap.pi_ext' fun j => LinearMap.ext_ring (rowForm_single _ i j)
  rw [← hA] at hφ
  obtain ⟨I, hI, h⟩ := exists_columnVectors hφ
  exact ⟨I, hI, _, (normalRows_chartCoords hI h).symm ▸ isCoframe_dualRows hφ h⟩

variable {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- A pair whose point lies in the closure of the points of a closed set belongs to the set. -/
theorem mem_of_range_pairPoint_subset_closure (hS : IsZariskiClosedPair S)
    {W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
    (hW : Set.range (pairPoint W) ⊆ closure {z | ∃ p ∈ pairPoint '' S, z ∈ Set.range p}) :
    W ∈ S := by
  obtain ⟨I, hI, x, hx⟩ := exists_isCoframe_normalRows W.1
  obtain ⟨J, hJ, x', hx'⟩ := exists_isCoframe_normalRows W.2
  let c : Spec (.of (MvPolynomial (ChartVariables I ⊕ ChartVariables J) ℂ)) ⟶
    (pairScheme n a b).left := pairChart ℂ hI hJ
  have : IsOpenImmersion c := inferInstanceAs (IsOpenImmersion (pairChart ℂ hI hJ))
  obtain ⟨W', hW', h₁, h₂⟩ : Sum.elim x x' ∈ pairSlice S I J := by
    refine mem_pairSlice_of_eval_eq_zero hS hI hJ fun q hq => ?_
    refine eval_eq_zero_of_mem_closure (pairScheme n a b).hom c
      (_root_.Grassmannian.pairChart_toBase ℂ hI hJ) (P := pairPoint '' S)
      (fun p ⟨W, _, hp⟩ => hp ▸ pairPoint_comp_hom W) (hW ?_) ?_
    · let t : Spec (.of ℂ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
      refine ⟨t, ?_⟩
      rw [pairPoint_eq_comp_pairChart hI hJ (x := Sum.elim x x') hx hx', ← map_aeval_apply _ t]
      exact Scheme.Hom.comp_apply _ _ _
    · rintro y ⟨W', hW', hy⟩
      obtain ⟨W₁, h₁⟩ := FurtherTheory.exists_isCoframe_of_pluckerCoord_ne_zero
        (pluckerCoord_normalRows hI (y ∘ Sum.inl))
      obtain ⟨W₂, h₂⟩ := FurtherTheory.exists_isCoframe_of_pluckerCoord_ne_zero
        (pluckerCoord_normalRows hJ (y ∘ Sum.inr))
      have h := pairPoint_injective
        (hy.trans (pairPoint_eq_comp_pairChart hI hJ (W := (W₁, W₂)) h₁ h₂).symm)
      exact hq y ⟨W', hW', h ▸ h₁, h ▸ h₂⟩
  have h : W' = W := Prod.ext (Grassmannian.ext (h₁.symm.trans hx))
    (Grassmannian.ext (h₂.symm.trans hx'))
  exact h ▸ hW'

variable (S) in
/-- The ideal of the functions on the product of two Grassmannians that vanish at the points of the
pairs in `S`. -/
def pairIdeal : (pairScheme n a b).left.IdealSheafData :=
  .vanishingIdeal ⟨closure {z | ∃ p ∈ pairPoint '' S, z ∈ Set.range p}, isClosed_closure⟩

instance : AlgebraicGeometry.IsReduced (pairIdeal S).subscheme :=
  Scheme.isReduced_subscheme_vanishingIdeal _

/-- **The complex points of the reduced closed subscheme** of a Zariski closed set `S` of pairs of
subspaces are the points of the pairs in `S`. -/
theorem exists_comp_eq_pairPoint_iff (hS : IsZariskiClosedPair S)
    (W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b) :
    W ∈ S ↔ ∃ y, y ≫ (pairIdeal S).subschemeι = pairPoint W := by
  have hK : Set.range (pairIdeal S).subschemeι =
      closure {z | ∃ p ∈ pairPoint '' S, z ∈ Set.range p} :=
    (pairIdeal S).range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  refine ⟨fun hW => ?_, fun ⟨y, hy⟩ => mem_of_range_pairPoint_subset_closure hS ?_⟩
  · refine (exists_comp_eq_iff_mem_range _ _ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)).2 ?_
    rw [hK]
    exact subset_closure ⟨_, ⟨W, hW, rfl⟩, Set.mem_range_self _⟩
  · rw [← hK, ← hy]
    rintro _ ⟨t, rfl⟩
    exact ⟨y t, (Scheme.Hom.comp_apply _ _ _).symm⟩

variable (S) in
/-- The **reduced closed subscheme** of the product of two Grassmannians with the complex points
`S`, as a scheme over `ℂ`. -/
def reducedSubscheme : Over (Spec (.of ℂ)) :=
  Over.mk ((pairIdeal S).subschemeι ≫ (pairScheme n a b).hom)

/-- **Nonsingular varieties are smooth schemes.**  A Zariski closed set `S` of pairs of subspaces of
`ℂ^n` is nonsingular if and only if the reduced closed subscheme of the product of the two
Grassmannians with the complex points `S` is smooth over `ℂ`. -/
theorem isNonsingularPair_iff_smooth (hS : IsZariskiClosedPair S) :
    IsNonsingularPair S ↔ Smooth (reducedSubscheme S).hom :=
  isNonsingularPair_iff_smooth_comp (pairIdeal S).subschemeι (exists_comp_eq_pairPoint_iff hS)

end Module.Grassmannian
