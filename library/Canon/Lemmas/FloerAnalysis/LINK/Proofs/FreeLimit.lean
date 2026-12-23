/-
The limit of discs of small free pairs with one old part.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeBands
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeChain
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeOuterCrossings
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Chain
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.ConfinedSequence

/-!
# The limit of discs of small free pairs

Let `t n → 0` and for each `n` a disc of a model of parameter `t n` be given whose domain off the
three small regions is one function `g + e`, the domain of an old class raised by a constant, with
`μ + 2 e k ≤ 1`.  Away from small squares its outer parts solve the equation of the diagram, and
at the points of open sets in every region they cross no oftener than `g + e`.  So by the count on
chains either `g + e` is zero and the ends are equal, or a subsequence has outer parts tending to
one disc of index one with the multiplicities `g + e`, and in every small band about the centre
there is a point all of whose crossings by the discs are near those of the limit.

## Main definitions

* `FloerAnalysis.Link.FreeNeckDisc`: a disc of a model with given old part.
* `FloerAnalysis.Link.IsFreeLimit`: a limit of a sequence of these.

## Main results

* `FloerAnalysis.Link.FreeSetup.exists_limit_or_zero`: the alternative.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Link

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}

/-- A disc of a model of parameter `t` from `(x, a)` to `(y, b)`, with multiplicities at most `N`
and those of `f` off the three regions, `v` in them. -/
structure FreeNeckDisc (S : FreeSetup P A J j₀) (τ η : ℝ)
    (O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)) (x y : P.D.Generator) (a b : Bool)
    (f : P.D.Surface → ℤ) (v : Fin 3 → ℤ) (N : ℕ) (t : ℝ) where
  /-- The scale is small. -/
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
  /-- The class. -/
  class' : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint scale).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint scale).addPair.upper))
    (freeGenerators S.target S.disjoint scale (x, a)).1
    (freeGenerators S.target S.disjoint scale (y, b)).1
  /-- Its domain. -/
  isDomain : IsDomain (range ∘ (freePairData S.target S.disjoint scale).addPair.lower)
    (range ∘ (freePairData S.target S.disjoint scale).addPair.upper) class'
    (freeDomain S.coord τ (t ^ 40) f v)
  /-- The bound. -/
  le_bound : ∀ p ∈ offCurves (range ∘ (freePairData S.target S.disjoint scale).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint scale).addPair.upper), ∀ n,
    IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint scale).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint scale).addPair.upper) p class' n → n ≤ (N : ℤ)
  /-- The disc. -/
  disc : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))
  /-- It is a disc of the path. -/
  mem_moduliSpace : disc ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) path
    (torus (range ∘ (freePairData S.target S.disjoint scale).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint scale).addPair.upper))
    (freeGenerators S.target S.disjoint scale (x, a)).1
    (freeGenerators S.target S.disjoint scale (y, b)).1 class'

variable {S : FreeSetup P A J j₀} {τ η : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {x y : P.D.Generator} {a b : Bool}
  {f : P.D.Surface → ℤ} {v : Fin 3 → ℤ} {N : ℕ}

/-- The split chart at radius `t ^ 6`. -/
def freeSplit (S : FreeSetup P A J j₀) (t : ℝ) :
    OpenPartialHomeomorph (SymmetricProductSpace P.D.Surface P.D.d × P.D.Surface)
      (SymmetricProductSpace P.D.Surface (P.D.d + 1)) :=
  haveI : Nonempty P.D.Surface := ⟨S.coord.point 0⟩
  Stab.splitChart (coordOuter S.coord (t ^ 6)) (isOpen_coordDisc S.coord (t ^ 6))
    (disjoint_coordOuter_coordDisc S.coord (t ^ 6))

/-- The tuple of the points outside. -/
def FreeNeckDisc.outer {t : ℝ} (D : FreeNeckDisc S τ η O O' x y a b f v N t) (z : ℝ × ℝ) :
    SymmetricProductSpace P.D.Surface P.D.d :=
  ((freeSplit S t).symm (stripForm D.disc z)).1

/-- The squares of half side `δ` about `Z` confine a disc: off them it is split, has no point in
`t ^ 6 ≤ ‖ζ‖ ≤ t`, and its point inside is in `‖ζ‖ ≤ t ^ 26`, `t` away from the marks. -/
def FreeNeckDisc.IsConfinedBy {t : ℝ} (D : FreeNeckDisc S τ η O O' x y a b f v N t)
    {n : ℕ} (Z : Fin n → ℝ × ℝ) (δ : ℝ) : Prop :=
  ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, δ < dist z (Z i)) →
    stripForm D.disc z ∈ (freeSplit S t).target ∧
      (∀ p ∈ points (stripForm D.disc z), p ∈ (S.coord.coord 0).source →
        ‖S.coord.coord 0 p‖ ∉ Icc (t ^ 6) t) ∧
      ((freeSplit S t).symm (stripForm D.disc z)).2 ∈ (S.coord.coord 0).source ∧
      ‖S.coord.coord 0 ((freeSplit S t).symm (stripForm D.disc z)).2‖ ≤ t ^ 26 ∧
      ∀ m, t ≤ ‖S.coord.coord 0 ((freeSplit S t).symm (stripForm D.disc z)).2 / (t ^ 40 : ℝ) -
        freeMark τ η m‖

/-- A limit of a sequence of discs: a disc `u` of the path of the diagram, of index one and with
the multiplicities `f`, the outer parts off small squares tending to it in windows at the times
`c`, off a finite set `B` avoided by the squares, and in each band
`0 < ‖ζ‖ < r`, and in `1 / 4 < ‖ζ‖ < 2`, a point whose crossings by the discs tend to those by
`u`. -/
structure IsFreeLimit {t : ℕ → ℝ} (D : ∀ n, FreeNeckDisc S τ η O O' x y a b f v N (t n))
    (Z : ℕ → Fin (5 * N) → ℝ × ℝ) (δ : ℕ → ℝ) (c : ℕ → ℝ) (B : Set (ℝ × ℝ))
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)) : Prop where
  /-- The parameters tend to zero. -/
  tendsto_param : Tendsto t atTop (𝓝 0)
  /-- The squares are squares. -/
  pos : ∀ n, 0 < δ n
  /-- They shrink. -/
  tendsto_side : Tendsto δ atTop (𝓝 0)
  /-- They confine the discs. -/
  confined : ∀ n, (D n).IsConfinedBy (Z n) (δ n)
  /-- The limit is a disc. -/
  mem_moduliSpace : u ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
    (torus (range ∘ P.D.upper)) x.1 y.1 φ
  /-- It is not constant. -/
  nonconstant : ∃ z z', u z ≠ u z'
  /-- It has index one. -/
  index_one : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1
  /-- It has the multiplicities `f`. -/
  isDomain : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ f
  /-- The exceptional set is finite. -/
  finite : B.Finite
  /-- The outer parts tend to it. -/
  tendsto : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) \ B,
    Tendsto (fun p : ℕ × (ℝ × ℝ) => (D p.1).outer (p.2.1, p.2.2 + c p.1))
      (atTop ×ˢ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ \ B] z) (𝓝 (stripForm u z))
  /-- The squares avoid the points off `B`. -/
  avoid : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) \ B, ∃ r > 0, ∀ᶠ n in atTop, ∀ i,
    Disjoint (closedBall z r) (closedBall ((Z n i).1, (Z n i).2 - c n) (2 * δ n))
  /-- A point of a band inside with crossings near those of the limit. -/
  near_inner : ∀ r > 0, ∃ q ∈ coordBand S.coord 0 r, ∀ ρ > 0, ∀ᶠ n in atTop,
    ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q ∈ points (stripForm (D n).disc z) →
      ∃ z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        q ∈ points (stripForm u z₀) ∧ dist (z.1, z.2 - c n) z₀ ≤ ρ
  /-- A point of the wide band with crossings near those of the limit. -/
  near_wide : ∃ q ∈ coordBand S.coord (1 / 4) 2, ∀ ρ > 0, ∀ᶠ n in atTop,
    ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q ∈ points (stripForm (D n).disc z) →
      ∃ z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        q ∈ points (stripForm u z₀) ∧ dist (z.1, z.2 - c n) z₀ ≤ ρ

section Pointwise

variable {t : ℝ} (D : FreeNeckDisc S τ η O O' x y a b f v N t)

/-- Off the squares the outer part solves the equation of the diagram. -/
theorem FreeNeckDisc.isStripSolution_outer {n : ℕ} {Z : Fin n → ℝ × ℝ} {δ : ℝ}
    (hZ : D.IsConfinedBy Z δ) :
    IsStripSolution (torus (range ∘ P.D.upper)) (torus (range ∘ P.D.lower)) (fun z => J z.1)
      {z | ∀ i, δ < dist z (Z i)} D.outer := by
  have ho : IsOpen {z : ℝ × ℝ | ∀ i, δ < dist z (Z i)} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
  refine D.isModel.isStripSolution_outer D.mem_moduliSpace ho (fun z hz => (hZ z hz.2 hz.1).1)
    fun z hz => ?_
  obtain ⟨-, -, hs, h26, hm⟩ := hZ z ⟨Ioo_subset_Icc_self hz.2.1, mem_univ _⟩ hz.1
  exact D.isModel.cutoff_one _ hs h26 hm

/-- The outer part has the generators as its limits. -/
theorem FreeNeckDisc.tendsto_outer :
    Tendsto D.outer GLUB.stripBot (𝓝 x.1) ∧ Tendsto D.outer GLUB.stripTop (𝓝 y.1) :=
  ⟨D.isModel.tendsto_outer (GLUB.tendsto_stripForm_atBot D.mem_moduliSpace.2.1),
    D.isModel.tendsto_outer (GLUB.tendsto_stripForm_atTop D.mem_moduliSpace.2.1)⟩

/-- At a point of `U` farther out than the pair the disc crosses at most as often as `f`. -/
theorem FreeNeckDisc.finite_and_ncard_le (hτ : 0 < τ) {U : Set P.D.Surface} (hU : IsOpen U)
    (hU7 : ∀ q ∈ U, q ∈ (S.coord.coord 0).source → t ^ 7 < ‖S.coord.coord 0 q‖)
    (hUz : ∀ q ∈ U, ∀ x ∈ O', S.coord.point 0 ∈ points x → q ∉ points x)
    (hUV : ∀ q ∈ U, ∀ p : Fin P.D.d → P.D.Surface, (∃ l, p l = q) →
      SymmetricProductSpace.mk p ∈ A.nearDiagonal)
    (h33 : 3 * t ^ 33 < τ) {q : P.D.Surface} (hq : q ∈ U)
    (hqo : q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (stripForm D.disc z)}.Finite ∧
      ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (stripForm D.disc z)}.ncard : ℤ) ≤
        f q := by
  obtain ⟨hqn, hval⟩ := D.scale.freeDomain_of_outside (S := S) hτ f v hqo fun hs => by
    calc 3 * t ^ 40 = t ^ 7 * (3 * t ^ 33) := by ring
      _ < t ^ 7 * τ := mul_lt_mul_of_pos_left h33 (pow_pos D.isModel.pos 7)
      _ < ‖S.coord.coord 0 q‖ * τ := mul_lt_mul_of_pos_right (hU7 q hq hs) hτ
  exact D.isModel.finite_and_ncard_outer_le hU hU7 hUz hUV D.mem_moduliSpace hq hqn
    ((D.isDomain q hqn _).2 hval.symm)

end Pointwise

open Classical in
/-- **The alternative.**  The old part of the discs is zero and their ends are equal, or its index
is one and a subsequence has a limit. -/
theorem FreeSetup.exists_limit_or_zero {r : ℕ} {comp : Fin k → Fin r} (S : FreeSetup P A J j₀)
    (hP : P.IsValid comp) {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)}
    (hO' : ∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc S.coord 3) = 1)
    (hW : ∃ W, IsOpen W ∧ A.marked ⊆ W ∧ ∀ x ∈ O', ∀ p ∈ points x, p ∉ W)
    {τ η : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {x y : P.D.Generator}
    {a b : Bool} {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1}
    {g : P.D.Surface → ℤ} (hg : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ g) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ) {e : ℤ}
    (hμ1 : μ + 2 * e * k ≤ 1) {v : Fin 3 → ℤ} {N : ℕ} {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0))
    (D : ∀ n, FreeNeckDisc S τ η O O' x y a b (fun p => g p + e) v N (t n)) :
    (x = y ∧ ∀ q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), g q + e = 0) ∨
      (μ + 2 * e * k = 1 ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ (Z : ℕ → Fin (5 * N) → ℝ × ℝ) (δ : ℕ → ℝ) (c : ℕ → ℝ) (B : Set (ℝ × ℝ))
          (φ' : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1)
          (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)),
          IsFreeLimit (fun n => D (ψ n)) Z δ c B φ' u) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : CompactSpace P.D.Surface := P.D.isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace P.D.Surface P.D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Nonempty P.D.Surface := ⟨S.coord.point 0⟩
  have : LocallyConnectedSpace P.D.Surface := ChartedSpace.locallyConnectedSpace ℂ P.D.Surface
  set p₁ := S.coord.point 0 with hp₁
  -- the squares
  have htpos : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n => (D n).isModel.pos⟩
  have hcont : ∀ f : ℝ → ℝ, Continuous f → ∀ a, f 0 < a → ∀ᶠ n in atTop, f (t n) < a :=
    fun f hf a ha => (hf.continuousAt.tendsto.comp ht).eventually_lt_const ha
  obtain ⟨ψ₀, hψ₀, hprop⟩ := extraction_forall_of_eventually
    (P := fun n l => (∃ Z : Fin (5 * N) → ℝ × ℝ, (D l).IsConfinedBy Z (1 / ((n : ℝ) + 1))) ∧
      3 * t l ^ 33 < τ) fun n => (((htpos.eventually
        (S.exists_band_squares hO' hτ hη N (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))).mono
        fun l hl => hl (D l).scale _ _ _ _ (D l).isModel _ _ _ (D l).le_bound _
          (D l).mem_moduliSpace)).and
        (hcont (fun s => 3 * s ^ 33) (by fun_prop) τ (by simpa using hτ.1))
  choose Z hZ using fun n => (hprop n).1
  have h33 := fun n => (hprop n).2
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδdef
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  set D' := fun n => D (ψ₀ n) with hD'
  have ht' : Tendsto (fun n => t (ψ₀ n)) atTop (𝓝 0) := ht.comp hψ₀.tendsto_atTop
  -- the open sets
  obtain ⟨W, hWo, hmW, hWz⟩ := hW
  obtain ⟨-, ⟨-, -, hVo, -, hdiv, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  set Um : Set P.D.Surface := {q | ∀ p : Fin P.D.d → P.D.Surface, (∃ l, p l = q) →
      SymmetricProductSpace.mk p ∈ A.nearDiagonal} ∩ W ∩
    ((S.coord.coord 0).source ∩ S.coord.coord 0 ⁻¹' closedBall 0 3)ᶜ with hUm
  have hUmo : IsOpen Um := ((isOpen_setOf_forall_tuple_mem hVo).inter hWo).inter
    (Stab.isClosed_closedDisc_of_target S.coord S.target (by norm_num)).isOpen_compl
  have hregion : ∀ q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper),
      ∀ q' ∈ connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) q,
      g q' = g q := fun q hq q' hq' =>
    hg.eq_of_mem_connectedComponentIn (fun l => (P.D.isClosed_circles l).1)
      (fun l => (P.D.isClosed_circles l).2) hq hq'
  let M := {q : P.D.Surface // q ∈ A.marked ∧
    q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)}
  let p₀ : M ⊕ ℕ → P.D.Surface := Sum.elim (fun m => m.1) fun _ => p₁
  let band : ℕ → Set P.D.Surface := fun i =>
    Nat.casesOn i (coordBand S.coord (1 / 4) 2) fun i => coordBand S.coord 0 (1 / ((i : ℝ) + 1))
  let W₀ : M ⊕ ℕ → Set P.D.Surface := Sum.elim
    (fun m => Um ∩ connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) m.1)
    band
  have hcomp : connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) p₁ =
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z j₀) :=
    (connectedComponentIn_eq (S.source_subset (S.coord.point_mem 0))).symm
  have hband : ∀ i, ∀ q ∈ band i, q ∈ (S.coord.coord 0).source ∧ 0 < ‖S.coord.coord 0 q‖ ∧
      ‖S.coord.coord 0 q‖ < 2 := by
    rintro (_ | i) q ⟨hqs, hlo, hhi⟩
    · exact ⟨hqs, by linarith, hhi⟩
    · exact ⟨hqs, hlo, hhi.trans_le
        ((div_le_one (by positivity)).2 (by simp) |>.trans one_le_two)⟩
  have hbandne : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 4 → (coordBand S.coord a b).Nonempty :=
    fun a b ha hab hb => by
      have hζ : (((a + b) / 2 : ℝ) : ℂ) ∈ (S.coord.coord 0).target := by
        rw [S.target, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      refine ⟨_, (S.coord.coord 0).map_target hζ, ?_⟩
      rw [mem_preimage, (S.coord.coord 0).right_inv hζ, mem_ofPred_eq, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      constructor <;> linarith
  have hW₀o : ∀ i, IsOpen (W₀ i) := by
    rintro (m | _ | i)
    · exact hUmo.inter (isOpen_offCurves (fun l => (P.D.isClosed_circles l).1)
        fun l => (P.D.isClosed_circles l).2).connectedComponentIn
    all_goals
      exact (S.coord.coord 0).isOpen_inter_preimage
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))
  have hW₀ne : ∀ i, (W₀ i).Nonempty := by
    rintro (⟨m, hm, hmo⟩ | _ | i)
    · refine ⟨m, ⟨⟨fun p ⟨l, hl⟩ => hdiv ⟨p, ⟨l, hl ▸ hm⟩, rfl⟩, hmW hm⟩, fun h =>
        disjoint_left.1 S.disjoint_marked h.1 hm⟩, mem_connectedComponentIn hmo⟩
    · exact hbandne _ _ (by norm_num) (by norm_num) (by norm_num)
    · exact hbandne _ _ le_rfl (by positivity)
        (((div_le_one (by positivity)).2 (by simp)).trans (by norm_num))
  have hW₀p : ∀ i, W₀ i ⊆
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (p₀ i) := by
    rintro (m | i) q hq
    · exact hq.2
    · exact hcomp ▸ S.source_subset (hband i q hq).1
  have hW₀V : ∀ i, ∀ q ∈ W₀ i, ∀ p : Fin P.D.d → P.D.Surface, (∃ l, p l = q) →
      SymmetricProductSpace.mk p ∈ A.nearDiagonal := by
    rintro (m | i) q hq p ⟨l, hl⟩
    · exact hq.1.1.1 p ⟨l, hl⟩
    · exact S.mem_nearDiagonal _ ⟨q, mem_points_mk.2 ⟨l, hl⟩, (hband i q hq).1⟩
  -- the crossings of the discs
  have hq_off : ∀ i, ∀ q ∈ W₀ i, q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) :=
    fun i q hq => connectedComponentIn_subset _ _ (hW₀p i hq)
  have hp₀ : ∀ i, p₀ i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) := fun i =>
    connectedComponentIn_nonempty_iff.1 ((hW₀ne i).mono (hW₀p i))
  have hgq : ∀ i, ∀ q ∈ W₀ i, g q = g (p₀ i) := fun i q hq =>
    hregion _ (hp₀ i) q (hW₀p i hq)
  have hcross : ∀ i, ∀ q ∈ W₀ i, ∀ᶠ n in atTop, q ∉ closure (coordDisc S.coord (t (ψ₀ n) ^ 6)) ∧
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (stripForm (D' n).disc z)}.Finite ∧
      ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (stripForm (D' n).disc z)}.ncard : ℤ)
        ≤ g (p₀ i) + e := by
    intro i q hq
    have hev : ∀ᶠ n in atTop, q ∈ (S.coord.coord 0).source →
        t (ψ₀ n) ^ 6 < ‖S.coord.coord 0 q‖ := by
      by_cases hqs : q ∈ (S.coord.coord 0).source
      · have hpos : 0 < ‖S.coord.coord 0 q‖ := by
          rcases i with m | i
          · exact lt_of_lt_of_le three_pos
              (le_of_not_gt fun h => hq.1.2 ⟨hqs, mem_closedBall_zero_iff.2 h.le⟩)
          · exact (hband i q hq).2.1
        exact (Stab.eventually_pow_lt ht' (by norm_num) hpos).mono fun n hn _ => hn
      · exact Eventually.of_forall fun n h => absurd h hqs
    filter_upwards [hev] with n h6
    have hpos := (D' n).isModel.pos
    have hlt : t (ψ₀ n) < 1 := (D' n).isModel.lt_half.trans (by norm_num)
    refine ⟨mem_coordOuter S.target ((D' n).isModel.pow_bounds).1 h6, ?_⟩
    rw [← hgq i q hq]
    rcases i with m | i
    · refine (D' n).finite_and_ncard_le hτ.1 hUmo (fun p hp hps => ?_)
        (fun p hp z hz _ h => hWz z hz p h hp.1.2) (fun p hp => hp.1.1) (h33 n) hq.1
        (hq_off _ q hq)
      have h3 : 3 ≤ ‖S.coord.coord 0 p‖ := le_of_not_gt fun h => hp.2
        ⟨hps, mem_closedBall_zero_iff.2 h.le⟩
      linarith [pow_le_one₀ hpos.le hlt.le (n := 7)]
    · obtain ⟨hqs, -, hq2⟩ := hband i q hq
      refine (D' n).finite_and_ncard_le hτ.1 (U := coordBand S.coord (t (ψ₀ n) ^ 7) 3)
        ((S.coord.coord 0).isOpen_inter_preimage
          ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)))
        (fun p hp _ => hp.2.1)
        (fun p hp z hz hc => S.notMem_of_countP_eq_one (fun x hx => (hO' x hx).2)
          ⟨hp.1, mem_ball_zero_iff.2 hp.2.2⟩ (fun h => by
            have h' := hp.2.1
            rw [h, S.coord.coord_point 0, norm_zero] at h'
            linarith [pow_pos hpos 7]) hz hc)
        (fun p hp r' ⟨l, hl⟩ => S.mem_nearDiagonal _ ⟨p, mem_points_mk.2 ⟨l, hl⟩, hp.1⟩)
        (h33 n) ⟨hqs, lt_of_le_of_lt ?_ (h6 hqs), hq2.trans (by norm_num)⟩ (hq_off _ q hq)
      exact pow_le_pow_of_le_one hpos.le hlt.le (by norm_num)
  have hnn : ∀ i, 0 ≤ g (p₀ i) + e := fun i => by
    obtain ⟨q, hq⟩ := hW₀ne i
    obtain ⟨n, -, -, hn⟩ := (hcross i q hq).exists
    exact le_trans (Int.natCast_nonneg _) hn
  -- the chain of the outer parts
  obtain ⟨M₀, em, T⟩ := A.exists_isStripTarget
  have he : Topology.IsInducing em := T.isClosedEmbedding.isEmbedding.isInducing
  obtain ⟨C₀, hC₀⟩ := exists_forall_lintegral_outer_le S T.contMDiff
  have hdom : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (2 * δ n)) ⊆
      {z | ∀ i, δ n < dist z (Z n i)} := fun n z hz i =>
    lt_of_lt_of_le (by linarith [hδ0 n] : δ n < 2 * δ n)
      (not_lt.1 fun h => hz.2 (mem_iUnion.2 ⟨i, mem_ball.2 h⟩))
  have hoff : ∀ n (z : ℝ × ℝ), z ∉ ⋃ i, closedBall (Z n i) (2 * δ n) →
      ∀ i, δ n < dist z (Z n i) := fun n z hz i => by
    linarith [hδ0 n, not_le.1 fun h => hz (mem_iUnion.2 ⟨i, mem_closedBall.2 h⟩)]
  obtain ⟨ψ, m, c, B', w, p, hψ, hgap, hwin, hp, hp0, hp1, hchain⟩ :=
    T.exists_chain_on_domains (A.isStructureFamily_const S.good.1 Unit)
      (fun i a => ⟨(), by funext z; simp⟩)
      (fun r => ⟨id, (), strictMono_id, fun q z hz z' hz' =>
        A.tendsto_chartCoeff S.good.1 q hz hz'⟩)
      (Z := Z) (δ := fun n => 2 * δ n) (by simpa using hδ.const_mul 2)
      (r := fun _ => ()) (D := fun n => {z | ∀ i, δ n < dist z (Z n i)})
      (v := fun n => (D' n).outer) hdom
      (fun n => (D' n).isStripSolution_outer (hZ n)) (A := (C₀ : ℝ) * N)
      (fun n => by
        set U := (⋃ i, closedBall (Z n i) (2 * δ n))ᶜ with hUdef
        have hUo : IsOpen U := (isClosed_iUnion_of_finite fun i => isClosed_closedBall).isOpen_compl
        rw [sdiff_eq_compl_inter]
        refine (hC₀ _ _ _ _ _ _ _ _ _ _ (D' n).isModel _ _ _ _ (D' n).mem_moduliSpace N
          (D' n).le_bound U hUo fun z hz => (hZ n z ⟨Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
            (hoff n z hz.1)).1).trans ?_
        rw [ENNReal.ofReal_mul C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast])
      (x := fun _ => x.1) (y := fun _ => y.1) (fun _ => ⟨x.2.2, x.2.1⟩) (fun _ => ⟨y.2.2, y.2.1⟩)
      (fun n => (Stab.exists_forall_dist_lt he.continuous (D' n).tendsto_outer.1
        (D' n).tendsto_outer.2).1)
      (fun n => (Stab.exists_forall_dist_lt he.continuous (D' n).tendsto_outer.1
        (D' n).tendsto_outer.2).2)
  have hwin' : ∀ j, IsStripSolution (torus (range ∘ P.D.upper)) (torus (range ∘ P.D.lower))
      (fun z => J z.1) univ (w j) := fun j => (hwin j).1.choose_spec
  have hpre : ∀ i, ∀ q ∈ W₀ i, ∀ᶠ l in atTop,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | z ∉ ⋃ i, closedBall (Z (ψ l) i) (2 * δ (ψ l)) ∧
        q ∈ points ((D' (ψ l)).outer z)} ⊆
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (stripForm (D' (ψ l)).disc z)} ∧
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (stripForm (D' (ψ l)).disc z)}.Finite ∧
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (stripForm (D' (ψ l)).disc z)}.ncard ≤
        (g (p₀ i) + e).toNat := fun i q hq => by
    filter_upwards [hψ.tendsto_atTop.eventually (hcross i q hq)] with l ⟨hqc, hfin, hle⟩
    refine ⟨fun z hz => ⟨hz.1, (mem_points_outer_iff (hZ (ψ l) z
      ⟨Ioo_subset_Icc_self hz.1.1, mem_univ _⟩ (hoff _ z hz.2.1)).1 hqc).2 hz.2.2⟩, hfin, ?_⟩
    omega
  rcases S.good.chain_count hP he hW₀o hW₀ne hW₀p
      (fun q hq => by
        obtain ⟨m, hm, hmq⟩ := A.meetsEveryRegion q fun h => hq (by
          simpa only [curveUnion, mem_iUnion, mem_union, exists_or] using h)
        have hmq' : m ∈ connectedComponentIn
            (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) q := by
          convert hmq using 2
          simp only [offCurves, curveUnion, iUnion_union_distrib]
        exact ⟨Sum.inl ⟨m, hm, connectedComponentIn_subset _ _ hmq'⟩, hmq'⟩)
      hW₀V (Z := fun l => Z (ψ l)) (δ := fun l => 2 * δ (ψ l))
      (O := fun l => {z | ∀ i, δ (ψ l) < dist z (Z (ψ l) i)}) (v := fun l => (D' (ψ l)).outer)
      (fun l => hdom (ψ l)) (fun l => (D' (ψ l)).isStripSolution_outer (hZ (ψ l)))
      hμ (s := e) hμ1 (n := fun i => (g (p₀ i) + e).toNat)
      (fun i => (hg _ (hp₀ i) _).2 (by rw [Int.toNat_of_nonneg (hnn i)]; ring))
      (fun i q hq => (hpre i q hq).mono fun l ⟨hsub, hfin, hle⟩ =>
        ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans hle⟩)
      hgap (fun j => ⟨hwin' j, (hwin j).2.2.1, (hwin j).2.2.2⟩) hp (hp0 0) (hp1 0) hchain with
    ⟨-, hxy, -, hzero⟩ | ⟨rfl, hone, hlink⟩
  · exact Or.inl ⟨hxy, fun q hq => by linarith [(hg q hq _).1 (hzero q hq)]⟩
  obtain ⟨⟨u, φ', hu, hne, hug, hφ', hmult⟩, hexact⟩ := hlink 0
  refine Or.inr ⟨hone, fun n => ψ₀ (ψ n), hψ₀.comp hψ, fun n => Z (ψ n), fun n => δ (ψ n),
    fun n => c n 0, B' 0, φ', u, ?_⟩
  have hnear : ∀ i, ∃ q ∈ W₀ i, ∀ ρ > 0, ∀ᶠ n in atTop,
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q ∈ points (stripForm (D' (ψ n)).disc z) →
        ∃ z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          q ∈ points (stripForm u z₀) ∧ dist (z.1, z.2 - c n 0) z₀ ≤ ρ := fun i => by
    obtain ⟨q, hq, -, -, hfull⟩ := hexact i
    refine ⟨q, hq, fun ρ hρ => ?_⟩
    filter_upwards [hfull ρ hρ, hpre i q hq] with n ⟨hn, hd⟩ ⟨hsub, hfin, hle⟩ z hz hzq
    have heq := eq_of_subset_of_ncard_le hsub (hle.trans hn.ge) hfin
    have hzT := heq.ge (show z ∈ {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      q ∈ points (stripForm (D' (ψ n)).disc z)} from ⟨hz, hzq⟩)
    obtain ⟨z₀, hz₀, hq₀, hd'⟩ := hd z hz hzT.2.1 hzT.2.2
    exact ⟨z₀, hz₀, by rwa [hug z₀ ⟨Ioo_subset_Icc_self hz₀.1, mem_univ _⟩], hd'⟩
  have hlim := (hwin 0).2.2.1
  refine ⟨ht'.comp hψ.tendsto_atTop, fun n => hδ0 _, hδ.comp hψ.tendsto_atTop, fun n => hZ (ψ n),
    hu, hne, hφ', fun q hq n => ?_, hlim.finite, fun z hz => ?_, (hwin 0).2.2.2, fun r hr => ?_,
    hnear (Sum.inr 0)⟩
  · rw [hmult q hq, hg q hq]
    exact sub_eq_iff_eq_add
  · rw [hug z hz.1]
    exact Bubble.tendsto_of_tendstoLocallyUniformlyOn he hlim.tendsto
      ((hwin' 0).contMDiffOn.continuousOn.mono fun v hv => ⟨mem_univ v, hv.1⟩) hz
  · obtain ⟨i, hi⟩ := exists_nat_one_div_lt hr
    obtain ⟨q, ⟨hqs, hlo, hhi⟩, h⟩ := hnear (Sum.inr (i + 1))
    exact ⟨q, ⟨hqs, hlo, hhi.trans hi⟩, h⟩

end FloerAnalysis.Link

end
