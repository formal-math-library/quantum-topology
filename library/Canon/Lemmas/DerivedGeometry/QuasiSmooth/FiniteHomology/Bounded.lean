import Canon.Lemmas.DerivedGeometry.AnimatedDG.OrderedMonomial
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FiniteHomology.Perfect
import Canon.Lemmas.DerivedGeometry.SingularSupport.FiniteResolution

/-!
# The homology of an algebra with perfect differentials of amplitude `[0, 1]` is bounded

The algebra of `m` equations has nothing above degree `m`, as the bounding generators anticommute
and square to zero.  So an algebra that is near each prime given by finitely many equations has
homology in finitely many degrees, and is coherent as a module over itself.

* `DerivedGeometry.Koszul.eq_zero_of_lt`: nothing above the number of equations;
* `DerivedGeometry.exists_bound_homologyModule`: homology in finitely many degrees;
* `DerivedGeometry.isCoherent_self_of_isPerfectOfTorAmplitude`: coherence over itself.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

namespace Koszul

variable {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)

/-- A bounding generator kills the products that contain it. -/
theorem gen_mul_equationProduct (j : Fin m) : ∀ (d : ℕ) (w : Fin d → Fin m),
    j ∈ Set.range w → (generators f).gen (eqIndex f j) * equationProduct f d w = 0
  | 0, _, h => by
    obtain ⟨i, -⟩ := h
    exact i.elim0
  | d + 1, w, h => by
    have hmem : ∀ l, (generators f).gen (eqIndex f l) ∈ (algebra f).obj.deg ((1 : ℕ) : ℤ) :=
      fun l => (generators f).gen_mem (eqIndex f l)
    rw [equationProduct, ← mul_assoc]
    by_cases hj : w 0 = j
    · rw [hj, mul_self_eq_zero_of_odd odd_one (hmem j), zero_mul]
    · obtain ⟨i, hi⟩ := h
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · exact absurd hi hj
      · rw [mul_comm_degSign (hmem j) (hmem (w 0)), Algebra.smul_mul_assoc, mul_assoc,
          gen_mul_equationProduct j d (Fin.tail w) ⟨i, hi⟩, mul_zero, smul_zero]

/-- A product with a repeated bounding generator vanishes. -/
theorem equationProduct_eq_zero : ∀ (d : ℕ) (w : Fin d → Fin m),
    ¬ Function.Injective w → equationProduct f d w = 0
  | 0, _, h => absurd (fun a => a.elim0) h
  | d + 1, w, h => by
    rw [equationProduct]
    by_cases h0 : w 0 ∈ Set.range (Fin.tail w)
    · exact gen_mul_equationProduct f _ d _ h0
    · rw [equationProduct_eq_zero d (Fin.tail w) fun ht => h ?_, mul_zero]
      rw [← Fin.cons_self_tail w, Fin.cons_injective_iff]
      exact ⟨h0, ht⟩

/-- The algebra of `m` equations has nothing above degree `m`. -/
theorem eq_zero_of_lt {d : ℕ} (hd : m < d) {r : (algebra f).obj.carrier}
    (hr : r ∈ (algebra f).obj.deg d) : r = 0 := by
  obtain ⟨c, rfl⟩ := exists_eq_combination f d hr
  rw [combination_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [equationProduct_eq_zero f d w fun hw => absurd (Fintype.card_le_of_injective w hw) (by
    simpa using hd), zero_mul]

/-- An algebra with a map with acyclic linear fibre from that of `m` equations has no homology
above degree `m`. -/
theorem homologyModule_eq_zero {A : CommDGAlgCat.{u} k} (GA : FreeGenerators A)
    (φ : algebra f ⟶ A) (h : HasAcyclicLinearFibre φ (generators f)) {q : ℤ} (hq : (m : ℤ) < q)
    (y : A.homologyModule q) : y = 0 := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := toHomologyModule_surjective q y
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg m) hq.le)
  obtain ⟨b, hb, -, c, hc, e⟩ := h.exists_cycle_lift GA d hz.1 hz.2
  rw [toHomologyModule_eq_zero_iff]
  rw [eq_zero_of_lt f (Nat.cast_lt.1 hq) hb, map_zero, zero_add] at e
  exact ⟨c, hc, e.symm⟩

end Koszul

variable [IsNoetherianRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

include G in
set_option synthInstance.maxHeartbeats 100000 in
/-- Under the hypotheses of finite homology, the homology lives in finitely many degrees. -/
theorem exists_bound_homologyModule [hft : Algebra.FiniteType k A.zeroHomology]
    (hA : DGModule.IsPerfectOfTorAmplitude (DG.differentials A) 0 1) :
    ∃ M : ℕ, ∀ q : ℤ, (M : ℤ) < q → ∀ h : A.homologyModule q, h = 0 := by
  classical
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  choose x hx using fun i =>
    Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) (π (MvPolynomial.X i))
  have hsurj : Function.Surjective (Presentation.classMap x) := by
    rw [show Presentation.classMap x = π from MvPolynomial.algHom_ext fun i => by
      simp [Presentation.classMap, ← hx]
      rfl]
    exact hπ
  let θ : A.zeroHomology →+* A.homologyZero :=
    Ideal.Quotient.lift A.zeroBoundaries (zeroCycleClass A)
      fun c hc => (zeroCycleClass_eq_zero_iff c).2 hc
  let T : Set A.homologyZero :=
    {g | ∃ M : ℕ, ∀ q : ℤ, (M : ℤ) < q → ∀ h : A.homologyModule q, ∃ N : ℕ, g ^ N • h = 0}
  have hT : Ideal.span T = ⊤ := by
    by_contra hne
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨a, ha, M, f, φ, -, hφ⟩ :=
      Localisation.exists_koszul_map_near G x hA hsurj (p.comap θ)
    refine ha (hle (Ideal.subset_span ⟨M, fun q hq h => ?_⟩))
    exact Localisation.exists_pow_smul_eq_zero_of_cycles (Localisation.incl a) a q
      (Localisation.exists_pow_mul_mem_boundaries a) h
      (Koszul.homologyModule_eq_zero f (Localisation.generators a G) φ hφ hq _)
  obtain ⟨s, hsT, hs⟩ := Submodule.mem_span_finite_of_mem_span
    (show (1 : A.homologyZero) ∈ Submodule.span A.homologyZero T from
      (Ideal.eq_top_iff_one _).1 hT)
  choose M hM using fun g : {g // g ∈ s} => hsT g.2
  refine ⟨Finset.univ.sup M, fun q hq h => (Submodule.mem_bot A.homologyZero).1 ?_⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem ⊥ (s : Set A.homologyZero)
    ((Ideal.eq_top_iff_one _).2 hs) h fun g => ?_
  obtain ⟨N, hN⟩ := hM ⟨g.1, g.2⟩ q
    (lt_of_le_of_lt (Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ _))) hq) h
  exact ⟨N, (Submodule.mem_bot A.homologyZero).2 hN⟩

include G in
set_option synthInstance.maxHeartbeats 100000 in
/-- Under the same hypotheses the algebra is coherent as a module over itself. -/
theorem isCoherent_self_of_isPerfectOfTorAmplitude [Algebra.FiniteType k A.zeroHomology]
    (hA : DGModule.IsPerfectOfTorAmplitude (DG.differentials A) 0 1) :
    (DGModule.self A.obj).IsCoherent := by
  obtain ⟨M, hM⟩ := exists_bound_homologyModule G hA
  refine ⟨⟨0, M, fun n hn z hz => ?_⟩, fun n =>
    DGModule.hasFiniteHomology_self (finite_homologyModule_of_isPerfectOfTorAmplitude G hA n)⟩
  rcases hn with hn | hn
  · rw [G.eq_zero_of_neg hn hz.1]
    exact zero_mem _
  · exact (toHomologyModule_eq_zero_iff _).1 (hM n hn (toHomologyModule A n ⟨z, hz⟩))

end DerivedGeometry

end
