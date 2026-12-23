/-
Finitely many data for the discs of small free pairs of index at most one.
-/
import Canon.FloerAnalysis.PositivityEnergy.Proofs
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.LINK.FreeBounded
import Canon.Lemmas.FloerAnalysis.LINK.FreePositivity
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeLimit

/-!
# The data of the discs of small free pairs

The old part of a disc of the diagram with a small pair is constant on each region, so its values
at the finitely many marked points give it; for index at most one they and the values in the three
regions are bounded by one constant for all small pairs.  So of a sequence of such discs a
subsequence has one old part, one shifted index and the same three values and ends.

## Main results

* `FloerAnalysis.Link.eqOn_offCurves_of_marked`: two old parts equal at the marked points.
* `FloerAnalysis.Link.LinkPointed.IsValid.shifted_index_congr`: the shifted index from the old
  part.
* `FloerAnalysis.Link.FreeSetup.exists_subseq_neckDiscs`: the subsequence.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {k r : ℕ} {P : LinkPointed k} {comp : Fin k → Fin r}

/-- **Old parts equal at the marked points are equal.** -/
theorem eqOn_offCurves_of_marked (A : AnalyticData P.D) {x y x' y' : P.D.Generator}
    {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1}
    {φ' : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x'.1 y'.1}
    {g g' : P.D.Surface → ℤ} (hg : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ g)
    (hg' : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ' g') {e e' : ℤ}
    (h : ∀ q ∈ A.marked, q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) →
      g q + e = g' q + e') :
    EqOn (fun p => g p + e) (fun p => g' p + e')
      (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) := fun p hp => by
  rw [offCurves_eq] at hp
  obtain ⟨z, hz, hzc⟩ := A.meetsEveryRegion p hp
  rw [← offCurves_eq] at hzc hp
  have hzo := connectedComponentIn_subset _ _ hzc
  have e₁ := hg.eq_of_mem_connectedComponentIn (fun l => (P.D.isClosed_circles l).1)
    (fun l => (P.D.isClosed_circles l).2) hp hzc
  have e₂ := hg'.eq_of_mem_connectedComponentIn (fun l => (P.D.isClosed_circles l).1)
    (fun l => (P.D.isClosed_circles l).2) hp hzc
  simpa [e₁, e₂] using h z hz hzo

/-- **The shifted index depends on the old part alone.** -/
theorem LinkPointed.IsValid.shifted_index_congr (hP : P.IsValid comp) {x y : P.D.Generator}
    {φ φ' : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1}
    {g g' : P.D.Surface → ℤ} (hg : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ g)
    (hg' : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ' g') {μ μ' e e' : ℤ}
    (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ' μ')
    (h : ∀ i, g (P.w i) + e = g' (P.w i) + e') : μ + 2 * e * k = μ' + 2 * e' * k := by
  obtain ⟨M, L, hML⟩ := hP.gradings
  have h₁ := hML.1 x y φ μ (fun i => g (P.w i)) hμ
    fun i => (hg _ (P.w_mem_offCurves i) _).2 rfl
  have h₂ := hML.1 x y φ' μ' (fun i => g' (P.w i)) hμ'
    fun i => (hg' _ (P.w_mem_offCurves i) _).2 rfl
  have hsum : ∑ i, (g (P.w i) + e) = ∑ i, (g' (P.w i) + e') :=
    Finset.sum_congr rfl fun i _ => h i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  simp only [maslovDifference] at h₁ h₂
  linarith

/-- Without old part the ends have shifted index zero. -/
theorem LinkPointed.IsValid.shifted_index_of_eq_zero (hP : P.IsValid comp) {x : P.D.Generator}
    {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 x.1}
    {g : P.D.Surface → ℤ} (hg : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ g) {μ e : ℤ}
    (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ)
    (h : ∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), g p + e = 0) :
    μ + 2 * e * k = 0 := by
  obtain ⟨M, L, hML⟩ := hP.gradings
  have h₁ := hML.1 x x φ μ (fun i => g (P.w i)) hμ
    fun i => (hg _ (P.w_mem_offCurves i) _).2 rfl
  have hsum : ∑ i, (g (P.w i) + e) = 0 :=
    Finset.sum_eq_zero fun i _ => h _ (P.w_mem_offCurves i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  simp only [maslovDifference] at h₁
  linarith

variable {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k} {τ η : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)}

/-- The classes and discs of a model at one parameter: the data of a pair disc of index at most
one. -/
structure FreeIndexedDisc (S : FreeSetup P A J j₀) (τ η : ℝ)
    (O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)) (t : ℝ) where
  /-- The scale. -/
  scale : IsFreeScale τ (t ^ 40)
  /-- The cut-off of the split path. -/
  cutoff : P.D.Surface → ℝ
  /-- The cut-off of the zone. -/
  bump : ℝ → ℝ
  /-- The data. -/
  data : AnalyticData (freePairData S.target S.disjoint scale).addPair
  /-- The path. -/
  path : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))
  /-- It is a model. -/
  isModel : IsFreeNeckModel S τ η O O' t scale cutoff bump data path
  /-- The first end. -/
  x : P.D.Generator
  /-- The second end. -/
  y : P.D.Generator
  /-- The first point. -/
  a : Bool
  /-- The second point. -/
  b : Bool
  /-- The old class. -/
  oldClass : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1
  /-- Its domain. -/
  g : P.D.Surface → ℤ
  /-- The constant. -/
  e : ℤ
  /-- Its index. -/
  index : ℤ
  /-- The three values. -/
  v : Fin 3 → ℤ
  /-- `g` is the domain. -/
  isDomain_g : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) oldClass g
  /-- `index` is the index. -/
  isIndex : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) oldClass index
  /-- The values of the two bigons. -/
  sum_v : v 1 + v 2 = g (S.coord.point 0) + e + v 0 + a.toNat - b.toNat
  /-- The shifted index. -/
  old_le : index + 2 * e * k ≤ 1
  /-- The index. -/
  le_one : index + 2 * e * k + 2 * v 0 + a.toNat - b.toNat ≤ 1
  /-- The class of the disc. -/
  class' : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint scale).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint scale).addPair.upper))
    (freeGenerators S.target S.disjoint scale (x, a)).1
    (freeGenerators S.target S.disjoint scale (y, b)).1
  /-- Its domain. -/
  isDomain : IsDomain (range ∘ (freePairData S.target S.disjoint scale).addPair.lower)
    (range ∘ (freePairData S.target S.disjoint scale).addPair.upper) class'
    (freeDomain S.coord τ (t ^ 40) (fun p => g p + e) v)
  /-- The disc. -/
  disc : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))
  /-- It is a disc of the path. -/
  mem_moduliSpace : disc ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) path
    (torus (range ∘ (freePairData S.target S.disjoint scale).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint scale).addPair.upper))
    (freeGenerators S.target S.disjoint scale (x, a)).1
    (freeGenerators S.target S.disjoint scale (y, b)).1 class'

/-- The values of a pair disc of index at most one lie in one bounded interval. -/
theorem FreeIndexedDisc.exists_bound (S : FreeSetup P A J j₀) (hP : P.IsValid comp)
    (hτ : 0 < τ) :
    ∃ L : ℕ, ∀ {t : ℝ} (D : FreeIndexedDisc S τ η O O' t),
      (∀ i, D.v i ∈ Icc (0 : ℤ) L) ∧
      (∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), p ∉ (S.coord.coord 0).source →
        D.g p + D.e ∈ Icc (0 : ℤ) L) ∧
      ∀ p ∈ offCurves (range ∘ (freePairData S.target S.disjoint D.scale).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint D.scale).addPair.upper), ∀ n,
        IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint D.scale).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint D.scale).addPair.upper) p D.class' n →
        n ≤ (L : ℤ) := by
  obtain ⟨L, hL⟩ := exists_free_multiplicity_bound hP 1
  refine ⟨L, fun {t} D => ?_⟩
  have hnn : ∀ p ∈ offCurves (range ∘ (freePairData S.target S.disjoint D.scale).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint D.scale).addPair.upper),
      0 ≤ freeDomain S.coord τ (t ^ 40) (fun p => D.g p + D.e) D.v p := fun p hp =>
    GLUA.isClassMultiplicity_nonneg D.data.toNearlySymmetricData D.isModel.isPath
      D.mem_moduliSpace hp ((D.isDomain p hp _).2 rfl)
  obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex
    (freePairData S.target S.disjoint D.scale).addPair.isCurveFamily_lower
    (freePairData S.target S.disjoint D.scale).addPair.isCurveFamily_upper
    (freePairData S.target S.disjoint D.scale).addPair.crosses D.class').exists
  have hI := isMaslovIndex_free S.target S.disjoint D.scale hτ D.isDomain_g D.sum_v D.isDomain
    D.isIndex hμ
  rw [P.k_eq] at hI
  have hle := D.le_one
  have hbd := hL S.coord S.target S.disjoint τ _ D.scale hτ _ _ _ _ μ D.isDomain hμ (by omega) hnn
  obtain ⟨hout, hmid, hin⟩ := freeDomain_values S.target S.disjoint D.scale hτ D.isDomain_g D.e D.v
  refine ⟨fun i => ?_, fun p hp hs => ?_, fun p hp n hn => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := freeRegion_mem_regions S.target S.disjoint D.scale hτ i
    rw [← hin i p (hp' ▸ mem_connectedComponentIn hp)]
    exact ⟨hnn p hp, hbd p hp⟩
  · have hp' := mem_offCurves_of_notMem_source S.target S.disjoint D.scale hp hs
    rw [← hout p hs]
    exact ⟨hnn p hp', hbd p hp'⟩
  · rw [(D.isDomain p hp n).1 hn]
    exact hbd p hp

open Classical in
/-- **The subsequence.**  Of discs of index at most one a subsequence has one old part, one
shifted index, the same three values and the same ends, so it is a sequence of discs with given
old part. -/
theorem FreeSetup.exists_subseq_neckDiscs (S : FreeSetup P A J j₀) (hP : P.IsValid comp)
    (hτ : 0 < τ) {t : ℕ → ℝ} (E : ∀ n, FreeIndexedDisc S τ η O O' (t n)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L : ℕ,
      (∀ n, (E (ψ n)).index + 2 * (E (ψ n)).e * k = (E (ψ 0)).index + 2 * (E (ψ 0)).e * k) ∧
      ∃ D : ∀ n, FreeNeckDisc S τ η O O' (E (ψ 0)).x (E (ψ 0)).y (E (ψ 0)).a (E (ψ 0)).b
          (fun p => (E (ψ 0)).g p + (E (ψ 0)).e) (E (ψ 0)).v L (t (ψ n)),
        ∀ n, (D n).disc = (E (ψ n)).disc ∧ (D n).bump = (E (ψ n)).bump ∧
          (E (ψ n)).x = (E (ψ 0)).x ∧ (E (ψ n)).y = (E (ψ 0)).y ∧ (E (ψ n)).a = (E (ψ 0)).a ∧
          (E (ψ n)).b = (E (ψ 0)).b ∧ (E (ψ n)).v = (E (ψ 0)).v ∧
          EqOn (fun p => (E (ψ n)).g p + (E (ψ n)).e) (fun p => (E (ψ 0)).g p + (E (ψ 0)).e)
            (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) := by
  obtain ⟨L, hL⟩ := FreeIndexedDisc.exists_bound (η := η) (O := O) (O' := O') S hP hτ
  have : Finite P.D.Generator := P.D.finite_generator
  obtain ⟨K, ⟨hfin, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  let M := {q : P.D.Surface // q ∈ A.marked ∧
    q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)}
  have : Finite M := (hfin.subset fun q hq => hq.1).to_subtype
  let key : ℕ → P.D.Generator × P.D.Generator × Bool × Bool ×
      (Fin 3 → Icc (0 : ℤ) L) × (M → Icc (0 : ℤ) L) := fun n =>
    ((E n).x, (E n).y, (E n).a, (E n).b, fun i => ⟨_, (hL (E n)).1 i⟩, fun q =>
      ⟨_, (hL (E n)).2.1 q.1 q.2.2 fun hs => disjoint_left.1 S.disjoint_marked hs q.2.1⟩)
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber key
  obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (infinite_coe_iff.1 hc) : ∃ᶠ n in atTop, key n = c)
  have hkey : ∀ n, (E (ψ n)).x = (E (ψ 0)).x ∧ (E (ψ n)).y = (E (ψ 0)).y ∧
      (E (ψ n)).a = (E (ψ 0)).a ∧ (E (ψ n)).b = (E (ψ 0)).b ∧ (E (ψ n)).v = (E (ψ 0)).v ∧
      EqOn (fun p => (E (ψ n)).g p + (E (ψ n)).e) (fun p => (E (ψ 0)).g p + (E (ψ 0)).e)
        (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) := fun n => by
    have h := (hψc n).trans (hψc 0).symm
    simp only [key, Prod.mk.injEq] at h
    obtain ⟨hx, hy, ha, hb, hv, hg⟩ := h
    refine ⟨hx, hy, ha, hb, funext fun i => congrArg Subtype.val (congrFun hv i), ?_⟩
    exact eqOn_offCurves_of_marked A (E (ψ n)).isDomain_g (E (ψ 0)).isDomain_g fun q hq hqo =>
      congrArg Subtype.val (congrFun hg ⟨q, hq, hqo⟩)
  have hD : ∀ n, ∃ D : FreeNeckDisc S τ η O O' (E (ψ 0)).x (E (ψ 0)).y (E (ψ 0)).a (E (ψ 0)).b
      (fun p => (E (ψ 0)).g p + (E (ψ 0)).e) (E (ψ 0)).v L (t (ψ n)),
      D.disc = (E (ψ n)).disc ∧ D.bump = (E (ψ n)).bump := fun n => by
    obtain ⟨hx, hy, ha, hb, hv, hg⟩ := hkey n
    have hbd := (hL (E (ψ n))).2.2
    generalize E (ψ n) = F at hx hy ha hb hv hg hbd ⊢
    obtain ⟨hs, χ, β, B, J', hM, x, y, a, b, φ, g, e, μ, v, h₁, h₂, h₃, h₄, h₅, φ', hd, u, hu⟩ := F
    dsimp only at hx hy ha hb hv hg hbd
    subst hx hy ha hb hv
    exact ⟨⟨hs, χ, β, B, J', hM, φ', hd.congr (freeDomain_congr S.target S.disjoint hs hg _), hbd,
      u, hu⟩, rfl, rfl⟩
  choose D hDu hDb using hD
  refine ⟨ψ, hψ, L, fun n => ?_, D, fun n => ⟨hDu n, hDb n, hkey n⟩⟩
  obtain ⟨hx, hy, -, -, -, hg⟩ := hkey n
  generalize E (ψ n) = F at hx hy hg ⊢
  obtain ⟨hs, χ, β, B, J', hM, x, y, a, b, φ, g, e, μ, v, h₁, h₂, h₃, h₄, h₅, φ', hd, u, hu⟩ := F
  dsimp only at hx hy hg ⊢
  subst hx hy
  exact hP.shifted_index_congr h₁ (E (ψ 0)).isDomain_g h₂ (E (ψ 0)).isIndex fun i =>
    hg (P.w_mem_offCurves i)

end FloerAnalysis.Link

end
