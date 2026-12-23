/-
The projection of a disc of a small free pair is a disc of the diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.LINK.FreeIntertwining
import Canon.Lemmas.FloerAnalysis.LINK.FreeValidity
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.RegularPoint

/-!
# The projection of a disc of the pair

Let a disc of a free neck model stay in the two regions of the projection, where two points are in
the unit disc let the others with the centre form a tuple of `O` and the product be of the order
of `t ^ 40`, and where one point is near the centre let the cut-off be one there or the old path
be `i`.  Then its projection is a disc of the path of the diagram, and the two classes have the
same multiplicities at the points off the circles of both and off the closed disc of radius two.

## Main results

* `FloerAnalysis.Link.count_points_freeProjection`: the points away from the disc of radius two.
* `FloerAnalysis.Link.freeProjection_appendPoint`: the projection of a tuple with one point near.
* `FloerAnalysis.Link.hasMultiplicity_of_count_eq`: multiplicities only see the points near.
* `FloerAnalysis.Link.eqOn_of_multiplicity_iff`: the old part from the multiplicities.
* `FloerAnalysis.Link.IsFreeNeckModel.isClassMultiplicity_iff_of_projection`: the classes of a
  disc and of its projection.
* `FloerAnalysis.Link.IsFreeNeckModel.exists_projection`: the disc and its multiplicities.
-/

open Set Metric Filter Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open GLUA (mapDeriv)
open GLUB (flatPath)

/-! ### Multiplicities and the points of a disc -/

section Count

variable {S : Type*} [TopologicalSpace S] {d e : ℕ}

/-- A point occurs at exactly one place of an ordered tuple when its count is one. -/
theorem existsUnique_iff_count_eq_one [DecidableEq S] (p : Fin d → S) (w : S) :
    (∃! k, p k = w) ↔ (points (SymmetricProductSpace.mk p)).count w = 1 := by
  classical
  rw [Fintype.existsUnique_iff_card_one, points_mk, ← Fin.univ_val_map, Multiset.count_map,
    Finset.card_def, Finset.filter_val]
  simp [eq_comm]

variable [ChartedSpace ℂ S]

open Classical in
/-- Two discs with the same points in an open set have the same multiplicities there. -/
theorem hasMultiplicity_of_count_eq {V : Set S} (hV : IsOpen V) {w : S} (hw : w ∈ V)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S e)}
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a ∈ V,
      (points (diskExtension v z)).count a = (points (diskExtension u z)).count a)
    {n : ℤ} (hu : HasMultiplicity SymmetricProductSpace.mk w u n) :
    HasMultiplicity SymmetricProductSpace.mk w v n := by
  have hmem : ∀ {m : ℕ} (x : SymmetricProductSpace S m) (a : S),
      (∃ p, SymmetricProductSpace.mk p = x ∧ ∃ k, p k = a) ↔ a ∈ points x := by
    intro m x a
    refine ⟨fun ⟨p, hp, hk⟩ => hp ▸ mem_points_mk.2 hk, fun ha => ?_⟩
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, rfl, mem_points_mk.1 ha⟩
  have hiff : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a ∈ V,
      a ∈ points (diskExtension v z) ↔ a ∈ points (diskExtension u z) := fun z hz a ha => by
    rw [← Multiset.count_pos, h z hz a ha, Multiset.count_pos]
  obtain ⟨Z, ε, hZ, htr, hn⟩ := hu
  refine ⟨Z, ε, fun z hz => ?_, fun z₀ hz₀ => ?_, hn⟩
  · rw [hmem, hiff z hz w hw, ← hmem]
    exact hZ z hz
  · obtain ⟨hball, huniq, r, L, hr, hrc, hrm, hrest⟩ := htr z₀ hz₀
    have hz : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hball.le
    refine ⟨hball, fun q hq => ?_, r, L, hr, hrc, ?_, hrest⟩
    · obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (diskExtension u z₀)
      rw [existsUnique_iff_count_eq_one, hq, h z₀ hz w hw, ← hp,
        ← existsUnique_iff_count_eq_one]
      exact huniq p hp
    · filter_upwards [hrm, hrc.eventually_mem (hV.mem_nhds (hr ▸ hw)),
        isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hball)] with z hz' hrV hzb
      rwa [hmem, hiff z (ball_subset_closedBall hzb) _ hrV, ← hmem]

end Count

/-! ### The projection away from the disc -/

section Coordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c : BoundaryCoordinates X 1} {d : ℕ} {β : ℝ → ℝ} {ρ : ℝ}

omit [RiemannSurface X] in
open Classical in
/-- The projection keeps the points off the closed disc of radius two. -/
theorem count_points_freeProjection (hρ' : 2 * ρ ≤ 1) (h1 : ∀ r ≤ ρ, β r = 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) (hβ : ∀ r, β r ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace X (d + 1)} (hy : y ∈ pairRegion c β ρ ∪ innerRegion c ρ) {a : X}
    (ha : a ∉ closure (coordDisc c 2)) :
    (points (freeProjection c β ρ y)).count a = (points y).count a := by
  have hne : ∀ {b : X}, b ∈ coordDisc c 2 → a ≠ b := fun hb h => ha (subset_closure (h ▸ hb))
  rcases hy with hy | hy
  · obtain ⟨x, r, hyr, hr, hx, -, hZ⟩ := hy
    obtain ⟨p, q, hpq⟩ := Multiset.card_eq_two.1 (card_points x)
    have hp : p ∈ coordDisc c 1 := hx p (by simp [hpq])
    have hq : q ∈ coordDisc c 1 := hx q (by simp [hpq])
    rw [hpq] at hyr
    rw [hpq, show ({p, q} : Multiset X).map (c.coord 0) = {c.coord 0 p, c.coord 0 q} by simp]
      at hZ
    have hlt : ‖pairSum β {c.coord 0 p, c.coord 0 q}‖ < 2 := by
      rw [pairSum_pair]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (hβ _).1, abs_of_nonneg (hβ _).1]
      have := mem_ball_zero_iff.1 hp.2
      have := mem_ball_zero_iff.1 hq.2
      have := mul_le_of_le_one_left (norm_nonneg (c.coord 0 p)) (hβ ‖c.coord 0 q‖).2
      have := mul_le_of_le_one_left (norm_nonneg (c.coord 0 q)) (hβ ‖c.coord 0 p‖).2
      linarith
    have hZ' : (c.coord 0).symm (pairSum β {c.coord 0 p, c.coord 0 q}) ∈ coordDisc c 2 :=
      ⟨(c.coord 0).map_target hZ, by
        rw [mem_preimage, (c.coord 0).right_inv hZ]; exact mem_ball_zero_iff.2 hlt⟩
    rw [(points_freeProjection_of_pair hyr hp hq fun x hx1 h =>
        hr x hx1 (subset_closure (coordDisc_mono c one_le_two h))).1,
      Multiset.count_cons_of_ne (hne hZ'), hyr, Multiset.count_add]
    simp [hne (coordDisc_mono c one_le_two hp), hne (coordDisc_mono c one_le_two hq)]
  · rw [freeProjection_of_inner hρ' h1 h0 hy]
    set Θ := Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
      (disjoint_coordOuter_coordDisc c _)
    have he : (Θ.symm y).2 ∈ coordDisc c 2 :=
      coordDisc_mono c (by linarith) ((Stab.mem_splitChart_source _ _ _).1 (Θ.map_target hy.1)).2
    conv_rhs => rw [← Θ.right_inv hy.1, ← Prod.mk.eta (p := Θ.symm y), points_splitChart_coordOuter,
      Multiset.count_cons_of_ne (hne he)]

/-- A tuple with one point inside `‖ζ‖ < ρ` and the others off the coordinate is in the second
region. -/
theorem appendPoint_mem_innerRegion (hc : (c.coord 0).target = ball 0 4) (hρ : 0 < ρ)
    (hρ' : 2 * ρ ≤ 1) {x : SymmetricProductSpace X d} {e : X}
    (hx : ∀ a ∈ points x, a ∉ (c.coord 0).source) (he : e ∈ coordDisc c ρ) :
    appendPoint (x, e) ∈ innerRegion c ρ := by
  set Θ := Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _)
  have hsrc : (x, e) ∈ Θ.source := (Stab.mem_splitChart_source _ _ _).2
    ⟨fun a ha => mem_coordOuter hc (by linarith) fun h => absurd h (hx a ha),
      coordDisc_mono c (by linarith) he⟩
  have hΘ : Θ (x, e) = appendPoint (x, e) :=
    SymmetricProductSpace.ext (by rw [points_splitChart_coordOuter, points_appendPoint])
  rw [← hΘ]
  exact ⟨Θ.map_source hsrc, by
    change Θ.symm (Θ (x, e)) ∈ univ ×ˢ coordDisc c ρ
    rw [Θ.left_inv hsrc]
    exact ⟨mem_univ _, he⟩⟩

omit [RiemannSurface X] in
/-- Where one point only is in the coordinate the projection forgets it. -/
theorem freeProjection_appendPoint (hρ' : 2 * ρ ≤ 1) (h1 : ∀ r ≤ ρ, β r = 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {x : SymmetricProductSpace X d} {e : X}
    (hx : ∀ a ∈ points x, a ∉ (c.coord 0).source)
    (hy : appendPoint (x, e) ∈ pairRegion c β ρ ∪ innerRegion c ρ) :
    freeProjection c β ρ (appendPoint (x, e)) = x := by
  classical
  have honly : ∀ b ∈ points (appendPoint (x, e)), b ∈ (c.coord 0).source → b = e :=
      fun b hb hs => by
    rw [points_appendPoint] at hb
    exact (Multiset.mem_cons.1 hb).resolve_right fun hbx => hx b hbx hs
  rcases hy with ⟨z, r, hyr, -, hz, -, -⟩ | hy
  · have h := congrArg (fun s : Multiset X => Multiset.card (s.filter (· ∈ (c.coord 0).source))) hyr
    simp only [points_appendPoint, Multiset.filter_add, Multiset.card_add] at h
    rw [Multiset.filter_eq_self.2 fun b hb => (hz b hb).1, card_points, Multiset.filter_cons,
      Multiset.filter_eq_nil.2 hx, add_zero] at h
    split_ifs at h <;> simp at h <;> omega
  · rw [freeProjection_of_inner hρ' h1 h0 hy]
    set Θ := Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
      (disjoint_coordOuter_coordDisc c _)
    have hpts : points (appendPoint (x, e)) =
        (Θ.symm (appendPoint (x, e))).2 ::ₘ points (Θ.symm (appendPoint (x, e))).1 := by
      conv_lhs => rw [← Θ.right_inv hy.1]
      exact points_splitChart_coordOuter _ _
    have he : (Θ.symm (appendPoint (x, e))).2 = e := honly _ (hpts ▸ Multiset.mem_cons_self _ _)
      ((Stab.mem_splitChart_source _ _ _).1 (Θ.map_target hy.1)).2.1
    rw [points_appendPoint, he, Multiset.cons_inj_right] at hpts
    exact SymmetricProductSpace.ext hpts.symm

omit [RiemannSurface X] in
/-- The projection carries the torus of a circle in the coordinate and circles off it to the
torus of the latter. -/
theorem freeProjection_mem_torus (hρ' : 2 * ρ ≤ 1) (h1 : ∀ r ≤ ρ, β r = 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {γ : Fin d → Circle → X} {b : Circle → X}
    (hγ : ∀ i, Disjoint (range (γ i)) (c.coord 0).source) {y : SymmetricProductSpace X (d + 1)}
    (hT : y ∈ torus (range ∘ (Fin.cons b γ : Fin (d + 1) → Circle → X)))
    (hy : y ∈ pairRegion c β ρ ∪ innerRegion c ρ) :
    freeProjection c β ρ y ∈ torus (range ∘ γ) := by
  obtain ⟨p, hp, rfl⟩ := hT
  rw [← Fin.cons_self_tail p, ← appendPoint_mk] at hy ⊢
  have htail : ∀ i, Fin.tail p i ∈ range (γ i) := fun i => by
    simpa [Fin.tail] using hp i.succ
  rw [freeProjection_appendPoint hρ' h1 h0 (fun a ha => ?_) hy]
  · exact ⟨Fin.tail p, htail, rfl⟩
  · obtain ⟨i, rfl⟩ := mem_points_mk.1 ha
    exact disjoint_left.1 (hγ i) (htail i)

end Coordinates

/-! ### The old part -/

/-- **The old part.**  An old class and one of the pair with the same multiplicities at the points
off all circles and off the closed disc of radius two have the same old part. -/
theorem eqOn_of_multiplicity_iff {k : ℕ} {P : LinkPointed k}
    {c : BoundaryCoordinates P.D.Surface 1} {τ l : ℝ} (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
    (h : IsFreeScale τ l) (hτ : 0 < τ) {x y : P.D.Generator}
    {φ₀ ψ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1}
    {g₀ g : P.D.Surface → ℤ} (hg₀ : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ₀ g₀) {e : ℤ}
    {V : Fin 3 → ℤ} {a b : Bool}
    {φ : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
      (torus (range ∘ (freePairData hc hdis h).addPair.upper))
      (freeGenerators hc hdis h (x, a)).1 (freeGenerators hc hdis h (y, b)).1}
    (hdom : IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) φ (freeDomain c τ l (fun p => g₀ p + e) V))
    (hg : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) ψ g)
    (hiff : ∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper),
      p ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) →
      p ∉ closure (coordDisc c 2) → ∀ n,
      (IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) p ψ n ↔
        IsClassMultiplicity (range ∘ (freePairData hc hdis h).addPair.lower)
          (range ∘ (freePairData hc hdis h).addPair.upper) p φ n)) :
    EqOn (fun p => g₀ p + e) g (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) := by
  obtain ⟨hout, hmid, -⟩ := freeDomain_values hc hdis h hτ hg₀ e V
  have hout2 : ∀ p, p ∉ (c.coord 0).source → p ∉ closure (coordDisc c 2) := fun p hp hpc =>
    mem_coordOuter hc (by norm_num) (fun hs => absurd hs hp) hpc
  have hbase : g₀ (c.point 0) + e = g (c.point 0) := by
    set e₃ : ℂ := ((3 / l : ℝ) : ℂ)
    have hl := h.pos
    have h3 : (1 : ℝ) < 3 / l := by
      rw [lt_div_iff₀ hl]
      have := h.small
      have := h.le_one
      linarith
    have hb : e₃ ∈ ball (0 : ℂ) (4 / l) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      gcongr
      norm_num
    have hlo : 0 < lowerFn τ e₃ ∧ 0 < upperFn τ e₃ := by
      have h9 : 0 < 3 / l * (3 / l) - 1 := by nlinarith
      constructor <;> simp only [lowerFn, upperFn, e₃, Complex.normSq_ofReal, Complex.ofReal_im] <;>
        nlinarith [mul_pos hτ h9]
    have hs := freePoint_mem_source hc h hb
    have hn : ∀ i, freePoint c l e₃ ∉ freeRegion c τ l i := by
      rintro i ⟨e', he', hee⟩
      obtain rfl := (isDisc_freePoint hc h.pos).injOn
        (freePiece_subset_scaled h hτ i he') hb hee
      obtain ⟨h1, h2⟩ := he'
      fin_cases i <;> simp [freeSign] at h1 h2 <;> linarith
    have hn2 : freePoint c l e₃ ∉ closure (coordDisc c 2) :=
      mem_coordOuter hc (by norm_num) fun _ => by
        rw [freePoint, (c.coord 0).right_inv ((mem_ball_iff_mem_target hc h.pos).1 hb),
          ← Complex.ofReal_mul, mul_div_cancel₀ _ hl.ne', Complex.norm_real]
        norm_num
    have hoff := (freePoint_notMem_iff hc hdis h hτ hb).2 ⟨hlo.1.ne', hlo.2.ne'⟩
    have hold := source_subset_offCurves hdis hs
    have hp := (hdom _ hoff _).1 ((hiff _ hold hoff hn2 _).1 ((hg _ hold _).2 rfl))
    rw [hmid _ hs hn, apply_eq_centre hc hdis
      (eventually_and_hasCorners_of_isDomain hg).1 hs] at hp
    exact hp.symm
  intro p hp
  by_cases hs : p ∈ (c.coord 0).source
  · show g₀ p + e = g p
    rw [apply_eq_centre hc hdis (eventually_and_hasCorners_of_isDomain hg₀).1 hs,
      apply_eq_centre hc hdis (eventually_and_hasCorners_of_isDomain hg).1 hs, hbase]
  · have hp' := mem_offCurves_of_notMem_source hc hdis h hp hs
    show g₀ p + e = g p
    rw [← hout p hs]
    exact ((hdom _ hp' _).1 ((hiff _ hp hp' (hout2 p hs) _).1 ((hg _ hp _).2 rfl))).symm

/-! ### The disc -/

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η t : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}

/-- A generator with one of the two points is in the second region, over the old generator. -/
theorem IsFreeNeckModel.freeGenerators_projection (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
    (g : P.D.Generator) (b : Bool) :
    (freeGenerators S.target S.disjoint h (g, b)).1 ∈ innerRegion S.coord (t ^ 10) ∧
      freeProjection S.coord β (t ^ 10) (freeGenerators S.target S.disjoint h (g, b)).1 = g.1 := by
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  have hn : ‖((t ^ 40 : ℝ) : ℂ) * (if b then -1 else 1)‖ < t ^ 10 := by
    have : ‖((t ^ 40 : ℝ) : ℂ) * (if b then -1 else 1)‖ = t ^ 40 := by
      cases b <;> simp [abs_of_pos hM.pos]
    rw [this]
    exact pow_lt_pow_right_of_lt_one₀ hM.pos (by linarith [hM.lt_half]) (by norm_num)
  have ht : ((t ^ 40 : ℝ) : ℂ) * (if b then -1 else 1) ∈ (S.coord.coord 0).target := by
    rw [S.target, mem_ball_zero_iff]
    linarith
  have hd : freePoint S.coord (t ^ 40) (if b then -1 else 1) ∈ coordDisc S.coord (t ^ 10) :=
    ⟨(S.coord.coord 0).map_target ht, by
      rw [mem_preimage, freePoint, (S.coord.coord 0).right_inv ht]
      exact mem_ball_zero_iff.2 hn⟩
  have hgen : ∀ e ∈ points g.1, e ∉ (S.coord.coord 0).source := fun e he hs => by
    obtain ⟨p, hp, hpg⟩ := g.2.1
    obtain ⟨i, rfl⟩ := mem_points_mk.1 (hpg.symm ▸ he : e ∈ points (SymmetricProductSpace.mk p))
    exact notMem_of_mem_source S.disjoint hs (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hp i⟩)))
  rw [coe_freeGenerators]
  have hi := appendPoint_mem_innerRegion S.target hρ hρ' hgen hd
  exact ⟨hi, freeProjection_appendPoint hρ' hM.beta_one hM.beta_zero hgen (Or.inr hi)⟩

/-- A disc between such generators that is in the two regions on the strip is in them everywhere. -/
theorem IsFreeNeckModel.diskExtension_mem_regions (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
    {x y : P.D.Generator} {a a' : Bool}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}
    (hW : IsWhitneyDisk (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
      (freeGenerators S.target S.disjoint h (x, a')).1
      (freeGenerators S.target S.disjoint h (y, a)).1 u)
    (hmem : ∀ q ∈ strip,
      stripForm u q ∈ pairRegion S.coord β (t ^ 10) ∪ innerRegion S.coord (t ^ 10))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension u z ∈ pairRegion S.coord β (t ^ 10) ∪ innerRegion S.coord (t ^ 10) := by
  rw [StripDisc.diskExtension_apply hz]
  by_cases h1 : z = Complex.I
  · rw [hW.2.1 _ h1]; exact Or.inr (hM.freeGenerators_projection y a).1
  by_cases h2 : z = -Complex.I
  · rw [hW.1 _ h2]; exact Or.inr (hM.freeGenerators_projection x a').1
  have := hmem ((stripInv z).re, (stripInv z).im) ⟨StripDisc.re_stripInv_mem hz, mem_univ _⟩
  rwa [show stripForm u ((stripInv z).re, (stripInv z).im) =
      diskExtension u (stripMap (((stripInv z).re : ℂ) + (stripInv z).im * Complex.I)) from rfl,
    Complex.re_add_im, StripDisc.stripMap_stripInv h1 h2, StripDisc.diskExtension_apply hz] at this

open Classical in
/-- **The classes of a disc and of its projection.**  They have the same multiplicities at the
points off the circles of both and off the closed disc of radius two. -/
theorem IsFreeNeckModel.isClassMultiplicity_iff_of_projection
    (hM : IsFreeNeckModel S τ η O O' t h χ β A' J') {x y : P.D.Generator} {a a' : Bool}
    {φ' : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
      (freeGenerators S.target S.disjoint h (x, a')).1
      (freeGenerators S.target S.disjoint h (y, a)).1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
      (freeGenerators S.target S.disjoint h (x, a')).1
      (freeGenerators S.target S.disjoint h (y, a)).1 φ')
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
    {ψ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1}
    (hwd : IsWhitneyDisk (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1 v)
    (hψ : Quot.mk _ ⟨v, hwd⟩ = ψ)
    (hval : ∀ z ∈ closedBall (0 : ℂ) 1,
      diskExtension u z ∈ pairRegion S.coord β (t ^ 10) ∪ innerRegion S.coord (t ^ 10))
    (hdv : ∀ z ∈ closedBall (0 : ℂ) 1,
      diskExtension v z = freeProjection S.coord β (t ^ 10) (diskExtension u z))
    {q : P.D.Surface} (hq : q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hq' : q ∈ offCurves (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
    (hq2 : q ∉ closure (coordDisc S.coord 2)) (n : ℤ) :
    IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) q ψ n ↔
      IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint h).addPair.upper) q φ' n := by
  subst hψ
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  obtain ⟨hJ', hW, hcls, hsm, heq⟩ := hu
  -- multiplicities at a regular point nearby
  set c := S.coord
  obtain ⟨f, hf⟩ := exists_isDomain
    (Quot.mk _ ⟨v, hwd⟩ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) _ _)
  obtain ⟨g, hg⟩ := exists_isDomain φ'
  suffices hfg : f q = g q by rw [hf q hq n, hg q hq' n, hfg]
  have hnbhd : ∀ (D : PointedDiagram) {a b : SymmetricProductSpace D.Surface D.d}
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b}
      {g : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g →
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ᶠ p in 𝓝 q,
        p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧ g p = g q :=
    fun D _ _ _ _ hg q hq => ((isOpen_offCurves
      (fun i => (isCompact_range (D.isCurveFamily_lower.continuous i)).isClosed)
      fun i => (isCompact_range (D.isCurveFamily_upper.continuous i)).isClosed).eventually_mem
        hq).and (hg.eventually_eq D.isCurveFamily_lower D.isCurveFamily_upper hq)
  have hev := (isClosed_closure.isOpen_compl.eventually_mem (x := q)
    hq2).and
    ((hnbhd P.D hf q hq).and (hnbhd _ hg q hq'))
  obtain ⟨Q, hQ, hQo, hqQ⟩ := eventually_nhds_iff.1 hev
  obtain ⟨J₀, ⟨-, -, hVo, hdiag, -, -, -⟩, -⟩ := A'.exists_isNearlySymmetric
  obtain ⟨p, hpQ, hpreg⟩ := Bubble.exists_mem_forall_regular (ι := Unit) hVo hdiag hQo ⟨q, hqQ⟩
    (u := fun _ => u) (fun _ z hz => nodup_points_of_notMem hdiag fun hzV => by
      have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      rw [StripDisc.diskExtension_apply hzb] at hzV
      refine disjoint_left.1 A'.disjoint_closure (subset_closure hzV) ?_
      rcases le_total 0 z.re with hre | hre
      · exact Or.inl (hW.2.2.1 ⟨z, hzb⟩ hz hre)
      · exact Or.inr (hW.2.2.2 ⟨z, hzb⟩ hz hre))
    fun _ => Bubble.IsHolomorphicIn.of_mem_moduliSpace hM.isPath.2.1 ⟨hJ', hW, hcls, hsm, heq⟩
  obtain ⟨hp2, ⟨hpo, hfp⟩, hpn, hgp⟩ := hQ p hpQ
  obtain ⟨m, hm, -⟩ := Bubble.exists_hasMultiplicity_le_ncard_of_forall_regular
    (fun z hz hpz => mem_ball_of_mem_points hW
      (by simpa [offCurves, curveUnion, not_or, forall_and] using hpn) hz hpz) (hpreg ())
  have hmv : HasMultiplicity SymmetricProductSpace.mk p v m :=
    hasMultiplicity_of_count_eq isClosed_closure.isOpen_compl hp2 (fun z hz e he => by
      rw [hdv z hz]
      exact count_points_freeProjection hρ' hM.beta_one hM.beta_zero hM.beta_mem (hval z hz) he) hm
  rw [← hfp, ← hgp, ← (hf p hpo m).1 ⟨v, hwd, rfl, hmv⟩, ← (hg p hpn m).1 ⟨u, hW, hcls, hm⟩]

open Classical in
/-- **The projection of a disc is a disc of the diagram.**  Off the circles of both and off the
closed disc of radius two its class has the multiplicities of the class of the disc. -/
theorem IsFreeNeckModel.exists_projection (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
    (hOnd : ∀ x ∈ O, (points x).Nodup) {x y : P.D.Generator} {a a' : Bool}
    {φ' : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
      (freeGenerators S.target S.disjoint h (x, a')).1
      (freeGenerators S.target S.disjoint h (y, a)).1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
      (freeGenerators S.target S.disjoint h (x, a')).1
      (freeGenerators S.target S.disjoint h (y, a)).1 φ')
    {C₁ C₂ : ℝ} (hC₁ : 2 * t ≤ C₁) (hC₂ : t * C₂ ≤ 1)
    (hmem : ∀ q ∈ strip,
      stripForm u q ∈ pairRegion S.coord β (t ^ 10) ∪ innerRegion S.coord (t ^ 10))
    (hzone : ∀ q ∈ strip, stripForm u q ∈ pairRegion S.coord β (t ^ 10) →
      stripForm u q ∉ innerRegion S.coord (t ^ 10) →
      (∀ z : SymmetricProductSpace P.D.Surface P.D.d,
          points z = S.coord.point 0 ::ₘ
            (points (stripForm u q)).filter (· ∉ coordDisc S.coord 1) → z ∈ O) ∧
        C₁ * t ^ 40 ≤ ‖(discValues S.coord 1 (stripForm u q)).prod‖ ∧
        ‖(discValues S.coord 1 (stripForm u q)).prod‖ ≤ C₂ * t ^ 40)
    (hcut : ∀ q ∈ strip, stripForm u q ∈ innerRegion S.coord (t ^ 10) →
      (∀ e ∈ points (stripForm u q), e ∈ coordDisc S.coord (t ^ 10) → χ e = 1) ∨
        ∀ v, flatPath J q.1 (freeProjection S.coord β (t ^ 10) (stripForm u q)) v =
          Complex.I • v) :
    ∃ (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d))
      (ψ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1),
      v ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 ψ ∧
      (∀ q ∈ strip, stripForm v q = freeProjection S.coord β (t ^ 10) (stripForm u q)) ∧
      ∀ q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper),
        q ∈ offCurves (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint h).addPair.upper) →
        q ∉ closure (coordDisc S.coord 2) →
        ∀ n, IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) q ψ n ↔
          IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
            (range ∘ (freePairData S.target S.disjoint h).addPair.upper) q φ' n := by
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  set c := S.coord
  set ρ := t ^ 10 with hρdef
  obtain ⟨hJ', hW, hcls, hsm, heq⟩ := hu
  -- the circles of the diagram are off the coordinate
  have hlow : ∀ i, Disjoint (range (P.D.lower i)) (c.coord 0).source := fun i =>
    disjoint_left.2 fun p hp hs => notMem_of_mem_source S.disjoint hs
      (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hp⟩)))
  have hupp : ∀ i, Disjoint (range (P.D.upper i)) (c.coord 0).source := fun i =>
    disjoint_left.2 fun p hp hs => notMem_of_mem_source S.disjoint hs
      (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hp⟩)))
  have happ := hM.freeGenerators_projection
  -- every value of the disc is in the regions
  have hval := fun z hz => hM.diskExtension_mem_regions hW hmem (z := z) hz
  have hreg : ∀ z : closedBall (0 : ℂ) 1, u z ∈
      pairRegion S.coord β (t ^ 10) ∪ innerRegion S.coord (t ^ 10) := fun z => by
    simpa [StripDisc.diskExtension_apply z.2] using hval z z.2
  have hstrip : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ Complex.I → z ≠ -Complex.I →
      ((stripInv z).re, (stripInv z).im) ∈ strip ∧
        stripForm u ((stripInv z).re, (stripInv z).im) = diskExtension u z := fun z hz h1 h2 => by
    refine ⟨⟨StripDisc.re_stripInv_mem hz, mem_univ _⟩, ?_⟩
    show diskExtension u (stripMap (((stripInv z).re : ℂ) + (stripInv z).im * Complex.I)) = _
    rw [Complex.re_add_im, StripDisc.stripMap_stripInv h1 h2]
  set R := pairRegion (d := P.D.d) c β ρ ∪ innerRegion c ρ
  have hπ := contMDiffOn_freeProjection (c := c) (d := P.D.d) hρ hρ' hM.contDiff_beta hM.beta_one
    hM.beta_zero
  set v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d) :=
    ⟨fun z => freeProjection c β ρ (u z), hπ.continuousOn.comp_continuous u.continuous hreg⟩
  have hdv : ∀ z, diskExtension v z = freeProjection c β ρ (diskExtension u z) := fun z => by
    unfold diskExtension
    split_ifs <;> rfl
  have hwd : IsWhitneyDisk (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1 v :=
    ⟨fun z hz => (congrArg (freeProjection c β ρ) (hW.1 z hz)).trans (happ x a').2,
      fun z hz => (congrArg (freeProjection c β ρ) (hW.2.1 z hz)).trans (happ y a).2,
      fun z hn hre => freeProjection_mem_torus hρ' hM.beta_one hM.beta_zero hlow
        (hW.2.2.1 z hn hre) (hreg z),
      fun z hn hre => freeProjection_mem_torus hρ' hM.beta_one hM.beta_zero hupp
        (hW.2.2.2 z hn hre) (hreg z)⟩
  -- the equation
  have hRo : IsOpen R :=
    (isOpen_pairRegion hM.contDiff_beta hρ hM.beta_one).union isOpen_innerRegion
  have hsmv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin P.D.d → ℂ) ∞ (diskExtension v) (ball 0 1) :=
    (hπ.comp hsm fun z hz => hval z (ball_subset_closedBall hz)).congr fun z _ => hdv z
  have heqv : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin P.D.d → ℂ) (diskExtension v) z Complex.I =
        J (stripCoordinate z) (diskExtension v z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin P.D.d → ℂ) (diskExtension v) z (1 : ℂ)) := fun z hz => by
    have hz1 := mem_ball_zero_iff.1 hz
    have hs : stripCoordinate z = (stripInv z).re := by
      conv_lhs => rw [← HeegaardFloer.stripMap_stripInv hz1]
      exact StripDisc.stripCoordinate_stripMap ⟨re_stripInv_pos hz1, re_stripInv_lt_one hz1⟩
    have hsI : stripCoordinate z ∈ Icc (0 : ℝ) 1 := MultiplicityPositive.stripCoordinate_mem_Icc hz
    obtain ⟨hq, he⟩ := hstrip z (ball_subset_closedBall hz)
      (fun e => by simp [e] at hz1) fun e => by simp [e] at hz1
    have hzc := hval z (ball_subset_closedBall hz)
    have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin P.D.d → ℂ) (diskExtension v) z =
        (mapDeriv (e := P.D.d) (freeProjection c β ρ) (diskExtension u z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) (diskExtension u) z) := by
      rw [show diskExtension v = freeProjection c β ρ ∘ diskExtension u from funext hdv]
      exact mfderiv_comp z ((hπ.contMDiffAt (hRo.mem_nhds hzc)).mdifferentiableAt (by simp))
        ((hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
    have key : ∀ w, mapDeriv (e := P.D.d) (freeProjection c β ρ) (diskExtension u z)
        (flatPath J' (stripCoordinate z) (diskExtension u z) w) =
          flatPath J (stripCoordinate z) (freeProjection c β ρ (diskExtension u z))
            (mapDeriv (e := P.D.d) (freeProjection c β ρ) (diskExtension u z) w) := fun w => by
      by_cases hin : diskExtension u z ∈ innerRegion c ρ
      · have hc' := hcut _ hq (by rwa [he])
        rw [he, ← hs] at hc'
        exact (hM.intertwines_inner hsI hin hc' w).1
      · obtain ⟨hO, hlo, hhi⟩ := hzone _ hq (by rw [he]; exact hzc.resolve_right hin) (by rwa [he])
        rw [he] at hO hlo hhi
        refine (hM.intertwines_pair hsI hOnd (hzc.resolve_right hin) ?_ hC₁ hC₂ hlo hhi w).1
        intro _ z' hz'
        exact hO z' (by convert hz')
    rw [hdv z, hd]
    exact (congrArg (mapDeriv (e := P.D.d) (freeProjection c β ρ) (diskExtension u z))
      (heq z hz)).trans (key _)
  exact ⟨v, Quot.mk _ ⟨v, hwd⟩, ⟨S.good.1.1, hwd, rfl, hsmv, heqv⟩, fun q _ => hdv _,
    fun q hq hq' hq2 n => hM.isClassMultiplicity_iff_of_projection ⟨hJ', hW, hcls, hsm, heq⟩ hwd rfl
      hval (fun z _ => hdv z) hq hq' hq2 n⟩

end FloerAnalysis.Link

end
