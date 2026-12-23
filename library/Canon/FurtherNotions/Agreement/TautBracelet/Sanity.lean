import Canon.FurtherNotions.Agreement.TautBracelet
import Canon.CharacterVariety.Character.Sanity
import Canon.Lemmas.CharacterVariety.FiniteCyclic
import Canon.Lemmas.FurtherNotions.Bracelet.Class
import Canon.Lemmas.FurtherNotions.Bracelet.DoubledLoop
import Canon.Lemmas.FurtherNotions.Bracelet.HolonomyPaths
import Canon.Lemmas.FurtherNotions.Bracelet.HolonomyWinding
import Canon.Lemmas.FurtherNotions.Bracelet.LoopHolonomy
import Canon.Lemmas.FurtherNotions.Bracelet.Reversed
import Canon.Lemmas.FurtherNotions.Bracelet.TautExists
import Canon.Lemmas.FurtherNotions.Bracelet.TorusLoop
import Canon.Skein.Bracelet.Basic.Sanity
import Canon.Skein.Diagram.TautDiagram.Sanity

/-!
# Tests for bracelets as taut loops

Most examples live in the plane. With the marks `0` and `1`: the pair loop, the circle of radius `2`
about `0`; the doubled loop, a limaçon that runs twice round both marks and crosses itself once; and
the unit arc from `0` to `1`. With the mark `1`: the core loop round the mark, the far loop, which
contracts, and the kinked loop, a limaçon that runs once round the mark and crosses itself once. The
last example is a loop that runs twice round the torus.
-/

namespace FurtherNotions

open Set Complex CurveDiagram MarkedSurface FurtherNotions.Bracelet
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' L : CurveDiagram I S P} {k : ℕ}

/-! ### The bracelets of a loop -/

/-- A simple loop is its own first bracelet. -/
theorem isTautBracelet_one_self (hL : L.IsLoop) (h : L.IsSimple) : IsTautBracelet L 1 L :=
  have hj : 0 < L.nL := by rw [hL.2]; exact one_pos
  ⟨one_pos, hL, h, hL, isTautDiagram_of_cross_eq_empty h.1 h.2, ⟨0, hj⟩, ⟨0, hj⟩, _, Path.refl _,
    Path.refl _, Or.inl (pow_one _).symm⟩

/-- There is no bracelet of order `0`: the source sets it to be the number `2`. -/
theorem not_isTautBracelet_zero : ¬ IsTautBracelet L 0 D := fun h => lt_irrefl 0 h.1

/-- A taut loop that is freely homotopic, off the marked points, to a simple loop `L` run through
`k` times is a `k`-th bracelet of `L`. -/
theorem isTautBracelet_of_isPowerPath (hk : 0 < k) (hL : L.IsSimple) (hD : D.IsLoop)
    (hT : D.IsTautDiagram) {j : Fin D.nL} (h : L.IsPowerPath k fun s => D.path (.inr j) s) :
    IsTautBracelet L k D := by
  obtain ⟨i, x, δ, ε, h'⟩ := (isPowerPath_iff h.1).1 h
  exact ⟨hk, h.1, hL, hD, hT, i, j, x, δ, ε, Or.inl h'⟩

/-- The direction of a bracelet does not matter: a taut loop that runs backwards along a `k`-th
bracelet is one too. -/
theorem IsTautBracelet.of_backwards (h : IsTautBracelet L k D) (hD' : D'.IsLoop)
    (hT : D'.IsTautDiagram) (hD : ∀ i j s, D'.path (.inr j) s = D.path (.inr i) (-s)) :
    IsTautBracelet L k D' := by
  obtain ⟨hk, hL, hs, -, -, i, j, x, δ, ε, h⟩ := h
  let j' : Fin D'.nL := ⟨0, by rw [hD'.2]; exact one_pos⟩
  obtain ⟨ε', hε⟩ := exists_loopHolonomy_eq_inv (hD j j') ε
  exact ⟨hk, hL, hs, hD', hT, i, j', x, δ, ε', by rw [hε, inv_inv]; exact h.symm⟩

/-- On an oriented surface a loop has a `k`-th bracelet exactly if it is simple and `k` is
positive. -/
theorem exists_isTautBracelet_iff {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S}
    (o : Manifold.Orientation (𝓡∂ 2) S) {L : CurveDiagram (𝓡∂ 2) S P} (hL : L.IsLoop) :
    (∃ D, IsTautBracelet L k D) ↔ 0 < k ∧ L.IsSimple :=
  ⟨fun ⟨_, h⟩ => ⟨h.1, h.2.2.1⟩, fun h => exists_isTautBracelet o hL h.2 h.1⟩

/-- In a representation of the fundamental group in `SL₂(ℂ)` a `k`-th bracelet of `L` has the trace
`T_k(t)`, where `t` is the trace of `L` and `T_k` the Chebyshev polynomial with
`T_k(x + x⁻¹) = x ^ k + x⁻¹ ^ k`.  The paths to the two loops do not matter. -/
theorem IsTautBracelet.character_eq (h : IsTautBracelet L k D) {x : ((P : Set S)ᶜ : Set S)}
    (ρ : FundamentalGroup ((P : Set S)ᶜ : Set S) x →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {i : Fin L.nL} {j : Fin D.nL} (δ : Path x (L.loopPath i).1) (ε : Path x (D.loopPath j).1) :
    CharacterVariety.character ρ (D.loopHolonomy j ε) =
      (Polynomial.Chebyshev.C ℂ k).eval (CharacterVariety.character ρ (L.loopHolonomy i δ)) := by
  obtain ⟨-, hL, -, hD, -, i', j', x', δ', ε', h⟩ := h
  obtain rfl : i' = i := Fin.ext (by have := hL.2; omega)
  obtain rfl : j' = j := Fin.ext (by have := hD.2; omega)
  rw [← CharacterVariety.character_pow]
  rcases h with h | h
  · obtain ⟨c, hc⟩ := isConj_iff.1
      (FundamentalGroup.isConj_holonomy (h.trans (zpow_natCast _ _).symm) δ ε)
    rw [← zpow_natCast]
    exact (congrArg _ hc.symm).trans (CharacterVariety.character_conj ρ _ c)
  · obtain ⟨c, hc⟩ := isConj_iff.1 (FundamentalGroup.isConj_holonomy (k := -k)
      ((inv_eq_iff_eq_inv.1 h).trans (by rw [zpow_neg, zpow_natCast]; rfl)) δ ε)
    rw [← CharacterVariety.character_inv ρ (_ ^ k), ← zpow_natCast, ← zpow_neg]
    exact (congrArg _ hc.symm).trans (CharacterVariety.character_conj ρ _ c)

/-! ### The bracelet of a lamination -/

/-- The bracelet of the empty lamination is `1`. -/
theorem isLaminationBracelet_iff_of_pairs_eq_empty {μ : IntegerLamination I S P}
    (h : μ.pairs = ∅) {x : SkeinAlgebra (P : Set S)} : IsLaminationBracelet μ x ↔ x = 1 := by
  simp [IsLaminationBracelet, h]

/-- The bracelet of an arc with the weight `a` is the `a`-th power of its class. -/
theorem isLaminationBracelet_iff_of_isArc {μ : IntegerLamination I S P} {a : ℕ+}
    (hL : L.IsArc) (h : μ.pairs = {(a, L)}) {x : SkeinAlgebra (P : Set S)} :
    IsLaminationBracelet μ x ↔ x = SkeinAlgebra.mk P L.support ^ (a : ℕ) := by
  have h0 : ∀ D, ¬ IsTautBracelet L a D := fun D hD => by
    have h1 := hD.2.1.1
    rw [hL.1] at h1
    exact one_ne_zero h1
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [h, Finset.prod_singleton]
    exact ((hy _ (h ▸ Finset.mem_singleton_self _)).resolve_left fun ⟨D, hD, _⟩ => h0 D hD).2
  · rintro rfl
    exact ⟨fun _ => SkeinAlgebra.mk P L.support ^ (a : ℕ), by simp [h, hL], by simp [h]⟩

/-- The bracelet of a loop with the weight `k` is the class of a `k`-th bracelet of the loop. -/
theorem isLaminationBracelet_iff_of_isLoop {μ : IntegerLamination I S P} {a : ℕ+}
    (hL : L.IsLoop) (h : μ.pairs = {(a, L)}) {x : SkeinAlgebra (P : Set S)} :
    IsLaminationBracelet μ x ↔ ∃ D, IsTautBracelet L a D ∧ x = SkeinAlgebra.mk P D.support := by
  have h0 : ¬ L.IsArc := fun h => by
    have h1 := hL.1
    rw [h.1] at h1
    exact one_ne_zero h1
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [h, Finset.prod_singleton]
    exact (hy _ (h ▸ Finset.mem_singleton_self _)).resolve_right fun h => h0 h.1
  · rintro ⟨D, hD, rfl⟩
    exact ⟨fun _ => SkeinAlgebra.mk P D.support, by simpa [h] using Or.inl ⟨D, hD, rfl⟩,
      by simp [h]⟩

end General

/-! ### Loops in the plane -/

/-- The pair loop is simple: it has no crossing, and it does not contract, since it runs round the
marks. -/
theorem isSimple_pairLoop : pairLoop.IsSimple := by
  refine ⟨cross_pairLoop, fun c => ?_⟩
  rcases c with i | j
  · exact i.elim0
  have h : ∀ z : Circle, (2 * z : ℂ) ≠ 0 := fun z => mul_ne_zero two_ne_zero z.coe_ne_zero
  refine not_isTrivialComponent_of_degree_ne_zero (p := 0) (κ := ⟨fun z => 2 * z, by fun_prop⟩)
    (by simp) (fun s => ?_) h ?_
  · change 2 * (Circle.exp (2 * Real.pi * s) : ℂ) = 0 + 2 * exp (2 * Real.pi * I * s)
    rw [coe_exp_two_pi_mul, zero_add]
  · rw [degree_directionFrom_eq (n := 1) (g := .const _ 2) (by simp) (fun z => ?_)]
    · exact one_ne_zero
    · change 2 * (z : ℂ) = 0 + (z : ℂ) ^ 1 * 2
      ring

/-- The doubled loop, which crosses itself once, is a second bracelet of the pair loop. -/
theorem isTautBracelet_doubledLoop :
    IsTautBracelet pairLoop 2 doubledLoop ∧ doubledLoop.cross.ncard = 1 :=
  ⟨isTautBracelet_of_isPowerPath two_pos isSimple_pairLoop isLoop_doubledLoop
    isTautDiagram_doubledLoop isPowerPath_doubledLoop, by rw [cross_doubledLoop, ncard_singleton]⟩

/-- A `k`-th bracelet in the plane winds `k` times as often round each marked point as the loop,
up to the direction. -/
theorem IsTautBracelet.logTurn_eq {P : Finset ℂ} {D L : CurveDiagram 𝓘(ℝ, ℂ) ℂ P} {k : ℕ}
    (h : IsTautBracelet L k D) {p : ℂ} (hp : p ∈ P) (i : Fin L.nL) (j : Fin D.nL) :
    logTurn D j p = k * logTurn L i p ∨ logTurn D j p = -(k * logTurn L i p) := by
  obtain ⟨-, hL, -, hD, -, i', j', x, δ, ε, h⟩ := h
  obtain rfl : i' = i := Fin.ext (by have := hL.2; omega)
  obtain rfl : j' = j := Fin.ext (by have := hD.2; omega)
  rcases h with h | h
  · exact Or.inl (by
      simpa using logTurn_eq_of_loopHolonomy (k := k) hp (h.trans (zpow_natCast _ _).symm))
  · exact Or.inr (by
      simpa using logTurn_eq_of_loopHolonomy (k := -k) hp
        ((inv_eq_iff_eq_inv.1 h).trans (by rw [zpow_neg, zpow_natCast])))

/-- The pair loop run backwards is a first bracelet of the pair loop as well, although its holonomy
is not that of the pair loop, but the inverse. -/
theorem exists_isTautBracelet_backwards :
    ∃ R, IsTautBracelet pairLoop 1 R ∧ R.support = pairLoop.support ∧
      ∀ (j : Fin R.nL) (x : ((({0, 1} : Finset ℂ) : Set ℂ)ᶜ : Set ℂ))
        (δ : Path x (pairLoop.loopPath (0 : Fin 1)).1) (ε : Path x (R.loopPath j).1),
          R.loopHolonomy j ε ≠ pairLoop.loopHolonomy (0 : Fin 1) δ := by
  have hL : pairLoop.IsLoop := ⟨rfl, rfl⟩
  obtain ⟨R, hR, hRs, hRL, h⟩ := exists_reversed hL isSimple_pairLoop (0 : Fin 1)
  refine ⟨R, (isTautBracelet_one_self hL isSimple_pairLoop).of_backwards hR
    (isTautDiagram_of_cross_eq_empty hRs.1 hRs.2) (fun i j s => ?_), hRL, fun j x δ ε hε => ?_⟩
  · rw [h j s, Subsingleton.elim (α := Fin 1) i 0]
  · obtain ⟨ε', hε'⟩ := exists_loopHolonomy_eq_inv (h j) δ
    have h1 := logTurn_eq_of_loopHolonomy (p := 0) (k := 1) (by simp) (hε.trans (zpow_one _).symm)
    have h2 := logTurn_eq_of_loopHolonomy (p := 0) (k := -1) (by simp)
      (hε'.trans (zpow_neg_one _).symm)
    rw [h1, logTurn_pairLoop (0 : Fin 1)] at h2
    exact two_pi_I_ne_zero (by push_cast at h2; linear_combination h2 / 2)

/-- The pair loop is not a second bracelet of itself: it runs round the marks once, not twice. -/
theorem not_isTautBracelet_two_pairLoop : ¬ IsTautBracelet pairLoop 2 pairLoop := fun h => by
  have h1 := h.logTurn_eq (p := 0) (by simp) (0 : Fin 1) (0 : Fin 1)
  have h2 := two_pi_I_ne_zero
  rw [logTurn_pairLoop (0 : Fin 1)] at h1
  rcases h1 with h1 | h1
  · exact h2 (by push_cast at h1; linear_combination -h1)
  · exact h2 (by push_cast at h1; linear_combination h1 / 3)

/-- Bracelets are taut: the kinked loop has the holonomy of the core loop, for some paths from a
base point, and it is not a first bracelet of it, since it has a needless crossing. -/
theorem not_isTautBracelet_kinkedLoop :
    (∃ (i : Fin coreLoop.nL) (x : ((({1} : Finset ℂ) : Set ℂ)ᶜ : Set ℂ))
      (δ : Path x (coreLoop.loopPath i).1) (ε : Path x (kinkedLoop.loopPath (0 : Fin 1)).1),
        kinkedLoop.loopHolonomy (0 : Fin 1) ε = coreLoop.loopHolonomy i δ ^ 1) ∧
      ¬ IsTautBracelet coreLoop 1 kinkedLoop :=
  ⟨(isPowerPath_iff ⟨rfl, rfl⟩).1 isPowerPath_kinkedLoop,
    fun h => not_isTautDiagram_kinkedLoop.2 h.2.2.2.2.1⟩

/-- Only simple loops have bracelets: the kinked loop, which crosses itself, and the far loop, which
contracts, have none. -/
theorem not_isTautBracelet_of_not_isSimple {k : ℕ} {D : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ)} :
    ¬ IsTautBracelet kinkedLoop k D ∧ ¬ IsTautBracelet farLoop k D :=
  ⟨fun h => by simpa [cross_kinkedLoop] using h.2.2.1.1,
    fun h => h.2.2.1.2 _ (isTrivialComponent_farLoop (.inr (0 : Fin 1)))⟩

open scoped Classical in
/-- In the plane with the marks `0` and `1`, the unit arc with the weight `3` and the pair loop with
the weight `2` form a lamination.  Its bracelet is the third power of the arc times the doubled
loop. -/
theorem exists_isLaminationBracelet :
    ∃ μ : IntegerLamination 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ),
      μ.pairs = {(3, unitArc), (2, pairLoop)} ∧
        IsLaminationBracelet μ (SkeinAlgebra.mk (({0, 1} : Finset ℂ) : Set ℂ) unitArc.support ^ 3 *
          SkeinAlgebra.mk (({0, 1} : Finset ℂ) : Set ℂ) doubledLoop.support) := by
  obtain ⟨μ, hμ⟩ := IntegerLamination.exists_pairs_eq_pair 3 2 connected_unitArc connected_pairLoop
    isIrreducible_unitArc isIrreducible_pairLoop_not_markLoop.1
    (by rw [support_unitArc_inter_pairLoop]; exact empty_subset _)
    (fun h => one_ne_zero h.nA_eq) fun h => zero_ne_one h.nA_eq
  refine ⟨μ, hμ, fun p => if p.1 = 3 then SkeinAlgebra.mk _ unitArc.support ^ 3 else
    SkeinAlgebra.mk _ doubledLoop.support, fun p hp => ?_, ?_⟩
  · rw [hμ, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Or.inr ⟨⟨rfl, rfl⟩, by simp⟩
    · exact Or.inl ⟨doubledLoop, isTautBracelet_doubledLoop.1, if_neg (by decide)⟩
  · rw [hμ, Finset.prod_pair fun h => by simpa using congrArg Prod.fst h, if_pos rfl,
      if_neg (by decide)]

/-! ### A loop on the torus -/

/-- On the torus without marked points, the loop `Circle × {1}` has a second bracelet with one
crossing, which runs twice round an annulus about the loop. -/
theorem exists_isTautBracelet_torus :
    ∃ L D : CurveDiagram ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∅, L.support = {q | q.2 = 1} ∧
      IsTautBracelet L 2 D ∧ D.cross.ncard = 1 ∧
        IsBracelet (∅ : Finset (Circle × Circle)) L.support 2 D.support := by
  obtain ⟨L, D, -, hL, hLS, hD, hT, h1, hp, hB⟩ := exists_torusBracelet
  exact ⟨L, D, hLS, isTautBracelet_of_isPowerPath two_pos hL hD hT
    (hp ⟨0, by rw [hD.2]; exact one_pos⟩), h1, hB⟩

/-- On the torus, the loop `Circle × {1}` with the weight `2` is a lamination.  Its bracelet is
`x ^ 2 - 2`, where `x` is the class of the loop. -/
theorem exists_isLaminationBracelet_torus :
    ∃ (μ : IntegerLamination ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∅) (L : _),
      μ.pairs = {(2, L)} ∧ L.support = {q | q.2 = 1} ∧
        IsLaminationBracelet μ (SkeinAlgebra.mk _ {q | q.2 = 1} ^ 2 - 2) := by
  obtain ⟨L, D, hLS, hD, -, hB⟩ := exists_isTautBracelet_torus
  have hL := hD.2.1
  obtain ⟨μ, hμ⟩ := IntegerLamination.exists_pairs_eq_singleton 2 L
    (by simp [Connected, hL.1, hL.2]) (isIrreducible_of_support_eq hLS hD.2.2.1.1)
  refine ⟨μ, L, hμ, hLS, (isLaminationBracelet_iff_of_isLoop hL hμ).2 ⟨D, hD, ?_⟩⟩
  rw [mk_eq_of_isBracelet hB, hLS, Nat.cast_ofNat, Polynomial.Chebyshev.C_two, map_sub, map_pow,
    Polynomial.aeval_X, map_ofNat]

end FurtherNotions
