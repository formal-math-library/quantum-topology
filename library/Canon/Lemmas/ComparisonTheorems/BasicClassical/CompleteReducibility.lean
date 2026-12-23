import Canon.Lemmas.Lie.ReductiveDecomposition

/-!
# Complete reducibility of the adjoint representation

The radical of a finite-dimensional Lie algebra over a field of characteristic zero is its centre
exactly when every ideal has a complementary ideal, that is, when the adjoint representation is
completely reducible.

## Main results

* `ComparisonTheorems.BasicClassical.hasCentralRadical_iff_complementedLattice`
-/

namespace ComparisonTheorems.BasicClassical

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g] [LieAlgebra k g]
  [Module.Finite k g]

/-- If the radical of a Lie algebra is its centre, every ideal has a complementary ideal: a
complement that is stable under the inner derivations, which exists by Weyl's theorem. -/
theorem exists_isCompl_of_radical_eq_center (h : radical k g = center k g) (I : LieIdeal k g) :
    ∃ J : LieIdeal k g, IsCompl I J := by
  have hfin : Module.Finite k (ad k g).range :=
    inferInstanceAs (Module.Finite k ((ad k g).range : Submodule k (Module.End k g)))
  have htriv : HasTrivialRadical k (ad k g).range :=
    hasTrivialRadical_range_ad_of_radical_eq_center h
  let W : LieSubmodule k (ad k g).range g :=
    { (I : Submodule k g) with
      lie_mem := fun {x v} hv => by
        obtain ⟨y, rfl⟩ := (ad k g).surjective_rangeRestrict x
        exact I.lie_mem (x := y) hv }
  obtain ⟨W', hW'⟩ := IsKilling.exists_isCompl_lieSubmodule k (ad k g).range W
  refine ⟨{ (W' : Submodule k g) with
    lie_mem := fun {x v} hv => W'.lie_mem (x := (ad k g).rangeRestrict x) hv }, ?_⟩
  rw [← LieSubmodule.isCompl_toSubmodule] at hW' ⊢
  exact hW'

/-- **Reductive Lie algebras and the adjoint representation.** The radical of a finite-dimensional
Lie algebra over a field of characteristic zero is its centre exactly when every ideal has a
complementary ideal. -/
theorem hasCentralRadical_iff_complementedLattice :
    HasCentralRadical k g ↔ ComplementedLattice (LieIdeal k g) := by
  refine ⟨fun h => ⟨exists_isCompl_of_radical_eq_center h.radical_eq_center⟩, fun h => ?_⟩
  set R := radical k g with hR
  -- two ideals with intersection zero commute
  have hcomm : ∀ I J : LieIdeal k g, IsCompl I J → ∀ x ∈ I, ∀ y ∈ J, ⁅x, y⁆ = 0 := by
    intro I J hIJ x hx y hy
    have h1 : ⁅x, y⁆ ∈ I ⊓ J := ⟨lie_mem_left k g I x y hx, J.lie_mem hy⟩
    rwa [hIJ.inf_eq_bot, LieSubmodule.mem_bot] at h1
  -- the derived ideal of the radical is its own derived ideal
  have hperf : ⁅R, R⁆ ≤ ⁅⁅R, R⁆, ⁅R, R⁆⁆ := by
    obtain ⟨C, hC⟩ := exists_isCompl ⁅R, R⁆
    have hRR : ⁅R, R⁆ ≤ R := LieSubmodule.lie_le_right R R
    have hdec : ∀ x ∈ R, ∃ d ∈ ⁅R, R⁆, ∃ c ∈ C, c ∈ R ∧ d + c = x := by
      intro x hx
      obtain ⟨d, hd, c, hc, rfl⟩ := (LieSubmodule.mem_sup _ _ x).1
        (hC.sup_eq_top ▸ LieSubmodule.mem_top x)
      exact ⟨d, hd, c, hc, by simpa using sub_mem hx (hRR hd), rfl⟩
    rw [LieSubmodule.lie_le_iff]
    intro x hx y hy
    obtain ⟨d, hd, c, hc, hcR, rfl⟩ := hdec x hx
    obtain ⟨d', hd', c', hc', hcR', rfl⟩ := hdec y hy
    have h1 : ⁅c, c'⁆ = 0 := by
      have h2 : ⁅c, c'⁆ ∈ ⁅R, R⁆ ⊓ C := ⟨LieSubmodule.lie_mem_lie hcR hcR', C.lie_mem hc'⟩
      rwa [hC.inf_eq_bot, LieSubmodule.mem_bot] at h2
    rw [add_lie, lie_add, lie_add, h1, hcomm _ _ hC d hd c' hc', ← lie_skew c d',
      hcomm _ _ hC d' hd' c hc, neg_zero, add_zero, add_zero, add_zero]
    exact LieSubmodule.lie_mem_lie hd hd'
  -- so the radical is abelian
  have hab : ⁅R, R⁆ = ⊥ := by
    obtain ⟨n, hn⟩ := (isSolvable_iff k R).1 inferInstance
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
    have h1 : ∀ m : ℕ, ⁅R, R⁆ ≤ derivedSeriesOfIdeal k g m R := by
      intro m
      induction m with
      | zero => exact LieSubmodule.lie_le_right R R
      | succ m ih =>
        rw [derivedSeriesOfIdeal_succ]
        exact hperf.trans (LieSubmodule.mono_lie ih ih)
    exact eq_bot_iff.2 (hn ▸ h1 n)
  obtain ⟨J, hJ⟩ := exists_isCompl R
  refine hasCentralRadical_of_radical_le k g fun y hy => ?_
  refine (LieModule.mem_maxTrivSubmodule k g g y).2 fun x => ?_
  obtain ⟨r, hr, j, hj, rfl⟩ := (LieSubmodule.mem_sup _ _ x).1
    (hJ.sup_eq_top ▸ LieSubmodule.mem_top x)
  have h1 : ⁅r, y⁆ ∈ ⁅R, R⁆ := LieSubmodule.lie_mem_lie hr hy
  rw [hab, LieSubmodule.mem_bot] at h1
  rw [add_lie, h1, zero_add, ← lie_skew, hcomm _ _ hJ y hy j hj, neg_zero]

end ComparisonTheorems.BasicClassical
