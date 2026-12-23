/-
Lemmas only: systems of orientations of a finger model that continue one of the smaller diagram.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Finger.Proofs.SmallerSigns
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.CrossingSigns
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.PolygonCounts

/-!
# Systems of a finger model

Let some system of a finger model give the half moon and the finger opposite signs over every
generator of the smaller diagram.  Then every system of the smaller diagram is continued by one of
the finger model with this property which gives a polygon with the upper new point appended the
sign of the polygon: two systems differ by a sign of the domains, and those of the smaller diagram
pass to the finger model.

## Main definitions

* `ComparisonTheorems.HatHomology.HasOppositeBigons`: some system gives the two bigons opposite signs.
* `ComparisonTheorems.HatHomology.ContinuesAt`: two systems agree at a new point.

## Main results

* `ComparisonTheorems.HatHomology.exists_system_finger`: the continued system.
-/

open Set Filter Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.BP
  FloerAnalysis.BP.PairData
open FarFloer.Based (IsDomainBetween IsDomainSign isDomainBetween_of_isDomain Systems
  exists_classSign exists_isDomainSign_of_two_le exists_system_of_domainSign)
open FarFloer.Signs (toBasedDiagram toBasedData HasAppendedSigns)
open FarFloer.Sutured (isDomainBetween_zero domainSign_zero polygonSign polygonSign_eq
  exists_class_of_isPolygonDomain)
open scoped Topology Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- A system that differs from another by one sign at the classes with a domain changes the sign of
the domain by it. -/
theorem polygonSign_eq_mul {B : FarFloer.Based.BasedDiagram} {A : FarFloer.Based.AnalyticData B}
    {o o' : Systems A} {x y : B.Generator} {f : B.Surface → ℤ} {ε : ℤˣ}
    (h : ∀ φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper)) x.1 y.1,
      IsDomain (range ∘ B.lower) (range ∘ B.upper) φ f →
        FloerAnalysis.Orientation.HasSignRatio (x := x) (y := y) o o' φ ε) :
    polygonSign A o' x y f = ε * polygonSign A o x y f := by
  unfold polygonSign
  rw [mul_finsum_mem]
  refine finsum_mem_congr rfl fun φ hφ => ?_
  rw [mul_finsum_mem]
  exact finsum_mem_congr rfl fun O _ =>
    FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (h φ hφ) _ O

/-- A disk sign that is a unit is had. -/
theorem hasDiskSign_of_isUnit {B : FarFloer.Based.BasedDiagram} {A : FarFloer.Based.AnalyticData B}
    {o : Systems A} {x y : B.Generator}
    {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    {φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper)) x.1 y.1}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace B.Surface B.d)}
    (h : IsUnit (o.diskSign (x := x) (y := y) J φ O)) :
    o.HasDiskSign (x := x) (y := y) J φ O (o.diskSign (x := x) (y := y) J φ O) := by
  unfold CoherentOrientation.diskSign at h ⊢
  split_ifs at h ⊢ with h1 h2
  exacts [h1, h2, absurd h not_isUnit_zero]

variable {D : PointedDiagram} {P : PairData D} {H V L : Set D.Surface} {j : Fin D.k}
  {x₀ y₀ : D.Surface}

/-- The two systems give a polygon of the smaller diagram and the polygon with the new point `u`
appended one sign. -/
def ContinuesAt (u : ↥(range P.a ∩ range P.b)) {A : AnalyticData D} {A' : AnalyticData P.addPair}
    (o : Systems (toBasedData A)) (o' : Systems (toBasedData A')) : Prop :=
  ∀ (t t' : D.Generator) (g : D.Surface → ℤ), IsPolygonClass D t t' g →
    polygonSign (toBasedData A') o' (P.generatorEquiv (t, u)) (P.generatorEquiv (t', u)) g =
      polygonSign (toBasedData A) o t t' g

/-- Some pair of systems continues at a new point where appending it keeps signs. -/
theorem exists_continuesAt (h : P.IsFingerModel H V L j x₀ y₀) {u : ↥(range P.a ∩ range P.b)}
    (hsign : HasAppendedSigns P u) (A : AnalyticData D) (A' : AnalyticData P.addPair) :
    ∃ (o : Systems (toBasedData A)) (o' : Systems (toBasedData A')), ContinuesAt u o o' := by
  obtain ⟨o, o', hsame⟩ := hsign A A'
  refine ⟨o, o', fun t t' g hg => ?_⟩
  obtain ⟨⟨φ, hφ, hμ⟩, -, hp⟩ := id hg
  obtain ⟨⟨φ', hφ', hμ'⟩, -, hp'⟩ := h.isPolygonClass_append u hg
  obtain ⟨ψ, v, hψ, hv, -⟩ := exists_class_of_isPolygonDomain (toBasedData A) hp
  obtain ⟨ψ', v', hψ', hv', -⟩ := exists_class_of_isPolygonDomain (toBasedData A') hp'
  obtain ⟨e, hu⟩ := polygonSign_eq (toBasedData A) o hφ hμ hp hψ hv
  obtain ⟨e', -⟩ := polygonSign_eq (toBasedData A') o' hφ' hμ' hp' hψ' hv'
  rw [e', e]
  exact Orientation.diskSign_eq o' (hsame t t' g hg ψ _ _ hψ ⟨v, hv, rfl⟩
    (hasDiskSign_of_isUnit (e ▸ hu)) ψ' _ hψ' ⟨v', hv', rfl⟩)

/-- The system gives the half moon and the finger, from `u` to `v`, opposite signs over every
generator of the smaller diagram. -/
def IsOppositeAt (H V : Set D.Surface) (u v : ↥(range P.a ∩ range P.b))
    {A' : AnalyticData P.addPair} (o' : Systems (toBasedData A')) : Prop :=
  ∀ t : D.Generator,
    polygonSign (toBasedData A') o' (P.generatorEquiv (t, u)) (P.generatorEquiv (t, v))
        (H.indicator 1) =
      -polygonSign (toBasedData A') o' (P.generatorEquiv (t, u)) (P.generatorEquiv (t, v))
        (V.indicator 1)

/-- For all data some system gives the half moon and the finger opposite signs over every
generator of the smaller diagram. -/
def HasOppositeBigons (P : PairData D) (H V : Set D.Surface) (u v : ↥(range P.a ∩ range P.b)) :
    Prop :=
  ∀ A' : AnalyticData P.addPair, ∃ o' : Systems (toBasedData A'), IsOppositeAt H V u v o'

/-- A function between two generators lies between them with a new point appended. -/
theorem isDomainBetween_append (hd2 : 2 ≤ D.d) {t t' : D.Generator} (u : ↥(range P.a ∩ range P.b))
    {g : D.Surface → ℤ} (hg : IsDomainBetween (toBasedDiagram D) t t' g) :
    IsDomainBetween (toBasedDiagram P.addPair) (P.generatorEquiv (t, u))
      (P.generatorEquiv (t', u)) g := by
  obtain ⟨φ, hφ⟩ := FloerAnalysis.exists_isDomain_of_hasCorners D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses hd2 hg.eq_on_regions hg.hasCorners t.2 t'.2
  exact isDomainBetween_of_isDomain (B := toBasedDiagram P.addPair)
    (P.isDomain_liftClass (e := u) hφ)

/-- A function on the regions of the smaller diagram is its own smaller function. -/
theorem isSmaller_self (h : P.IsFingerModel H V L j x₀ y₀)
    (u : ↥(range P.a ∩ range P.b)) {g : D.Surface → ℤ}
    (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) : IsSmaller P H V L j x₀ u u g g := by
  obtain ⟨hp, hj⟩ := h.toIsFinger.apply_eq u.2 hg
  exact ⟨hg, 0, fun x _ => by simp [hp, hj]⟩

/-- The smaller function of the half moon and of the finger is zero. -/
theorem isSmaller_zero (h : P.IsFingerModel H V L j x₀ y₀) :
    IsSmaller P H V L j x₀ x₀ y₀ (H.indicator 1) 0 ∧
      IsSmaller P H V L j x₀ x₀ y₀ (V.indicator 1) 0 := by
  have hw := h.w_notMem j
  have hp := h.p_notMem
  rw [mem_union, not_or] at hw hp
  obtain ⟨e1, e0⟩ := h.height_eq
  refine ⟨⟨fun _ _ => Eventually.of_forall fun _ => rfl, 0, fun x _ => ?_⟩,
    fun _ _ => Eventually.of_forall fun _ => rfl, -1, fun x _ => ?_⟩
  · simp [e1, e0, hw, hp]
  · simp [e1, e0, hw, hp, fingerDomain]

/-- **The continued system.** -/
theorem exists_system_finger (h : P.IsFingerModel H V L j x₀ y₀) (hd2 : 2 ≤ D.d)
    (hsign : HasAppendedSigns P ⟨x₀, h.mem_inter.1⟩)
    (hopp : HasOppositeBigons P H V ⟨x₀, h.mem_inter.1⟩ ⟨y₀, h.mem_inter.2⟩) {A : AnalyticData D}
    (A' : AnalyticData P.addPair) (o : Systems (toBasedData A)) :
    ∃ o' : Systems (toBasedData A'), ContinuesAt ⟨x₀, h.mem_inter.1⟩ o o' ∧
      IsOppositeAt H V ⟨x₀, h.mem_inter.1⟩ ⟨y₀, h.mem_inter.2⟩ o' := by
  set a : ↥(range P.a ∩ range P.b) := ⟨x₀, h.mem_inter.1⟩
  set b : ↥(range P.a ∩ range P.b) := ⟨y₀, h.mem_inter.2⟩
  obtain ⟨o₁, o₁', h₁⟩ := exists_continuesAt h hsign A A'
  obtain ⟨oc, hoc⟩ := hopp A'
  -- the signs of domains that carry the first pair of systems to the given ones
  obtain ⟨χ, hχ, hr⟩ := exists_classSign o₁ o
  obtain ⟨κ, hκ, hκχ⟩ := exists_isDomainSign_of_two_le (B := toBasedDiagram D) hd2 hχ
  obtain ⟨χ', hχ', hr'⟩ := exists_classSign o₁' oc
  obtain ⟨κ', hκ', hκχ'⟩ := exists_isDomainSign_of_two_le
    (B := toBasedDiagram P.addPair) (Nat.le_succ_of_le hd2) hχ'
  have hl : IsDomainSign (toBasedDiagram D) fun t t' g =>
      κ t t' g * κ' (P.generatorEquiv (t, a)) (P.generatorEquiv (t', a)) g := by
    refine ⟨fun hF hF' => ?_, fun k hF hF' hk => ?_⟩
    · rw [hκ.mul hF hF',
        hκ'.mul (isDomainBetween_append hd2 a hF) (isDomainBetween_append hd2 a hF')]
      exact mul_mul_mul_comm _ _ _ _
    · rw [hκ.add_const k hF hF' hk, hκ'.add_const k (isDomainBetween_append hd2 a hF)
        (isDomainBetween_append hd2 a hF') fun p hp => hk p (P.offCurves_subset hp)]
  obtain ⟨l', hl', hext⟩ := exists_isDomainSign_finger h hd2 hl
  obtain ⟨o', ho'⟩ := exists_system_of_domainSign hl' oc
  refine ⟨o', fun t t' g hg => ?_, fun t => ?_⟩
  · obtain ⟨⟨φ, hφ, -⟩, -, -⟩ := id hg
    have hb := isDomainBetween_of_isDomain (B := toBasedDiagram D) hφ
    rw [polygonSign_eq_mul fun ψ hψ => ho' _ _ ψ g hψ,
      polygonSign_eq_mul (o := o₁') fun ψ hψ => hκχ' ψ g hψ ▸ hr' _ _ ψ, h₁ t t' g hg,
      polygonSign_eq_mul (o := o₁) (o' := o) fun ψ hψ => hκχ ψ g hψ ▸ hr _ _ ψ,
      hext t t' a a g g (isDomainBetween_append hd2 a hb) hb
        (isSmaller_self h a (eventually_domain_eq D hφ)), Units.val_mul]
    linear_combination κ t t' g * polygonSign (toBasedData A) o₁ t t' g *
      Int.isUnit_mul_self (κ' (P.generatorEquiv (t, a)) (P.generatorEquiv (t', a)) g).isUnit
  · have hone : ∀ {f : D.Surface → ℤ},
        HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
          (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) f 1 →
        IsSmaller P H V L j x₀ x₀ y₀ f 0 →
        polygonSign (toBasedData A') o' (P.generatorEquiv (t, a)) (P.generatorEquiv (t, b)) f =
          polygonSign (toBasedData A') oc (P.generatorEquiv (t, a)) (P.generatorEquiv (t, b))
            f := by
      rintro f ⟨φ, hφ, -⟩ hs
      have hb := isDomainBetween_of_isDomain (B := toBasedDiagram P.addPair)
        (x := P.generatorEquiv (t, a)) (y := P.generatorEquiv (t, b)) hφ
      rw [polygonSign_eq_mul fun ψ hψ => ho' _ _ ψ f hψ,
        hext t t a b f 0 hb (isDomainBetween_zero (P := toBasedDiagram D) t) hs,
        domainSign_zero hl t, Units.val_one, one_mul]
    rw [hone (h.half t) (isSmaller_zero h).1, hone (h.finger t) (isSmaller_zero h).2]
    exact hoc t

end ComparisonTheorems.HatHomology

end
