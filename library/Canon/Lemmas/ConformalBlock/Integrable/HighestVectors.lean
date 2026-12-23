/-
An irreducible module of affine sl_N has one highest vector up to scale.
-/
import Canon.Lemmas.ConformalBlock.Integrable.Irreducible

/-!
# Highest vectors of irreducible modules of affine `sl_N`

In an irreducible module of level `K` a non-zero eigenvector of the diagonal killed by the
positive loops and the upper root matrices generates, so each of two such vectors is lowered from
the other.  Their weights add to zero and are both low, hence both vanish.

## Main results

* `LieAlgebra.AffineLaurent.mem_span_singleton_of_highest`.
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

open SpecialLinear

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : LevelModule hκ hκs (K : ℂ) M}

/-- Two low weights with zero sum vanish. -/
theorem Weight.IsLow.eq_zero_of_add_eq_zero {p q : Weight n} (hp : p.IsLow) (hq : q.IsLow)
    (h : p + q = 0) : p = 0 := by
  obtain rfl : q = -p := eq_neg_of_add_eq_zero_right h
  have hd : p.2 = 0 := le_antisymm (neg_nonneg.1 hq.2.1) hp.2.1
  have hsum : ∀ i, ∑ k ∈ Finset.Iic i, p.1 k = 0 := fun i => by
    have h1 := hp.2.2 i
    have h2 := hq.2.2 i
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Finset.sum_neg_distrib] at h2
    omega
  refine Prod.ext (funext fun i => ?_) hd
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    show p.1 i = 0
    rw [← hsum i, Finset.sum_eq_single i
      (fun k hk hki => ih k (lt_of_le_of_ne (Finset.mem_Iic.1 hk) hki))
      fun hi => absurd (Finset.mem_Iic.2 le_rfl) hi]

/-- **The highest vector is unique up to scale**: in an irreducible module an eigenvector of the
diagonal killed by the positive loops and the upper root matrices is a multiple of any non-zero
such vector. -/
theorem mem_span_singleton_of_highest
    (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace)
    (hirr : ∀ W : Submodule ℂ M, (∀ u, ∀ w ∈ W, ρ.toLieHom u w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v w : M} (hv : v ≠ 0)
    (hposv : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
    (hupperv : ∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
      ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v = 0)
    (hweightv : ∀ i : Fin (n + 1), ∃ c : ℂ, ρ.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v = c • v)
    (hposw : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) w = 0)
    (hupperw : ∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
      ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) w = 0)
    (hweightw : ∀ i : Fin (n + 1), ∃ c : ℂ, ρ.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) w = c • w) :
    w ∈ Submodule.span ℂ {v} := by
  classical
  rcases eq_or_ne w 0 with rfl | hw
  · exact zero_mem _
  obtain rfl : κ = (sl (Fin (n + 2)) ℂ).matrixTraceForm :=
    LinearMap.ext fun X => LinearMap.ext fun Y => (htr X Y).trans rfl
  have hgen : ∀ {u : M}, u ≠ 0 →
      ∀ S : Submodule ℂ M, u ∈ S → (∀ z, ∀ y ∈ S, ρ.toLieHom z y ∈ S) → S = ⊤ :=
    fun hu S hS hst => (hirr S hst).resolve_left fun h => hu ((Submodule.mem_bot ℂ).1 (h ▸ hS))
  have hρ := isSmoothModule_of_cyclic hposv (hgen hv)
  -- the second of two such vectors has a weight with respect to the first
  have key : ∀ (u u' : M) (l l' : Fin (n + 2) → ℂ), u ≠ 0 → u' ≠ 0 →
      (∀ p, ∀ y ∈ loweredSpace ρ u p, ∀ o,
        weightOperator hρ o y = weightValue (weightEnergy K l) l p o • y) →
      (∀ o, weightOperator hρ o u' = weightValue (weightEnergy K l') l' 0 o • u') →
      ⨆ p, loweredSpace ρ u p = ⊤ →
      ∃ p : Weight n, p.IsLow ∧ u' ∈ loweredSpace ρ u p ∧
        weightValue (weightEnergy K l') l' 0 = weightValue (weightEnergy K l) l p := by
    intro u u' l l' hu hu' hF hF' htop
    obtain ⟨p, y, hyS, hyp, hy⟩ := exists_loweredSpace_mem hF htop (S := Submodule.span ℂ {u'})
      (fun o z hz => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
        rw [map_smul, hF' o]
        exact Submodule.smul_mem _ c (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_span_singleton_self u') hu'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hyS
    have hmem : u' ∈ loweredSpace ρ u p :=
      (Submodule.smul_mem_iff _ (left_ne_zero_of_smul hy)).1 hyp
    refine ⟨p, by_contra fun h => hu' ?_, hmem,
      funext fun o => smul_left_injective ℂ hu' ((hF' o).symm.trans (hF p u' hmem o))⟩
    rwa [loweredSpace_eq_bot fun h' => h h'.1, Submodule.mem_bot] at hmem
  have hsetup : ∀ u : M, u ≠ 0 →
      (∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
        ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) u = 0) →
      (∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
        ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) u = 0) →
      (∀ i : Fin (n + 1), ∃ c : ℂ, ρ.toLieHom
        (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) u = c • u) →
      ∃ l : Fin (n + 2) → ℂ, (∀ p, ∀ y ∈ loweredSpace ρ u p, ∀ o,
        weightOperator hρ o y = weightValue (weightEnergy K l) l p o • y) ∧
        ⨆ p, loweredSpace ρ u p = ⊤ := by
    intro u hu hpos hupper hweight
    have hdiag := exists_eigenvalue_diagonal hweight
    choose l hl using fun a : Fin (n + 2) =>
      Submodule.mem_span_singleton.1 (hdiag _ (slProjection_single_mem_diagonalPart a))
    have hup : ∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
        modeMap ρ 0 (single i j h (1 : ℂ)) u = 0 := fun i j h hij => by
      rw [modeMap_zero]; exact hupper i j h hij
    exact ⟨l, fun p y hy => weightOperator_loweredSpace
      (fun m hm x => hpos _ x fun k hk => HahnSeries.coeff_single_of_ne ((hk.trans_lt hm).ne)) hup
      (fun a => (hl a).symm) hy, iSup_loweredSpace hpos hup hdiag (hgen hu)⟩
  obtain ⟨l, hF, htop⟩ := hsetup v hv hposv hupperv hweightv
  obtain ⟨l', hF', htop'⟩ := hsetup w hw hposw hupperw hweightw
  obtain ⟨p, hp, hwp, hval⟩ := key v w l l' hv hw hF (hF' 0 w (Submodule.subset_span .base)) htop
  obtain ⟨q, hq, -, hval'⟩ := key w v l' l hw hv hF' (hF 0 v (Submodule.subset_span .base)) htop'
  have hpq : p + q = 0 := by
    refine Prod.ext (funext fun a => ?_) ?_
    · have h1 := congrFun hval (some a)
      have h2 := congrFun hval' (some a)
      simp only [weightValue, Prod.fst_zero, Pi.zero_apply, Int.cast_zero, sub_zero] at h1 h2
      have h : ((p.1 a + q.1 a : ℤ) : ℂ) = 0 := by push_cast; linear_combination h1 + h2
      exact_mod_cast h
    · have h1 := congrFun hval none
      have h2 := congrFun hval' none
      simp only [weightValue, Prod.snd_zero, Int.cast_zero, add_zero] at h1 h2
      have h : ((p.2 + q.2 : ℤ) : ℂ) = 0 := by push_cast; linear_combination -h1 - h2
      exact_mod_cast h
  exact loweredSpace_zero_le (hp.eq_zero_of_add_eq_zero hq hpq ▸ hwp)

end LieAlgebra.AffineLaurent
