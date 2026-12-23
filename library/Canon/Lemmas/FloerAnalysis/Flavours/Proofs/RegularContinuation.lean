/-
Continuation in the flavour `+`: change of the path and of the data.
-/
import Canon.Lemmas.FloerAnalysis.CONT.ContinuationPoints
import Canon.Lemmas.FloerAnalysis.CONT.DataChange
import Canon.Lemmas.FloerAnalysis.Continuation.Unipotent
import Canon.Lemmas.FloerAnalysis.Flavours.MapCounts
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinChain
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.FamilyPoints

/-!
# The counts of `+` do not depend on the path or on the data

Let a set of generators of a diagram with one basepoint be closed under classes and have a domain
antichain, as all generators of an admissible diagram do.  A generic family joins two regular
paths of one choice of data.  Its solutions of index zero, counted with all multiplicities at the
basepoint, commute with the counts of discs on the set.  At multiplicity zero only the constants
go from a generator to itself and all other solutions lower a weight, as the antichain forbids
cycles of non-negative domains of index zero; so they are bijective on the hat complexes, and,
coming from classes of index zero, they pass the relative degrees
(Ozsváth and Szabó, Theorem 4.1 and p.52).  So the counts at the two paths are equivalent up to
every multiplicity, and, as two choices of data have a common regular path, the set is plus
equivalent to itself.  No parity enters.

## Main results

* `FloerAnalysis.AnalyticData.mapInputs`: the inputs of the continuation map.
* `FloerAnalysis.AnalyticData.areDegreeEquivalentUpTo_setCount`: two paths of one choice of data.
* `FloerAnalysis.FlavourLevels.arePlusEquivalentOn_refl`: change of the path and of the data.
* `FloerAnalysis.FlavourLevels.arePlusEquivalent_refl`: all generators of an admissible diagram.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis

namespace FlavourLevels

/-- In an antichain a non-negative domain of index zero from a generator to itself with no
multiplicity at the basepoints is zero, being comparable with its double. -/
theorem HasDomainAntichain.eq_zero {D : PointedDiagram} {S : Set D.Generator}
    (h : HasDomainAntichain D S) (x : D.Generator) (hx : x ∈ S) (φ : Cls D.lower D.upper x x)
    (f : D.Surface → ℤ) (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hfw : ∀ i, f (D.w i) ∈ (⊥ : AddSubmonoid ℤ))
    (hf0 : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) :
    ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0 := fun q hq =>
  add_eq_right.1 (h x hx x hx φ (juxtapose φ φ) f (f + f) 0 hφ
    ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 x.2 x.2
      hφ hφ _).2 (add_zero 0).symm) hf (isDomain_juxtapose x.2 x.2 x.2 hf hf)
    (fun i => by simp [AddSubmonoid.mem_bot.1 (hfw i)])
    (fun p hp => le_add_of_nonneg_left (hf0 p hp)) q hq).symm

end FlavourLevels

namespace AnalyticData

open Continuation (IsPathJoining IsRegularMember)

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1) (m : Fin D.k)
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : A.IsPath J₀) (hr₀ : D.IsMinusRegular p J₀)
  (hJ₁ : A.IsPath J₁) (hr₁ : D.IsMinusRegular p J₁)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hjoin : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
  (hreg : ∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
    ∀ u ∈ familyPoints K a b φ, (∃ z z', u z ≠ u z') →
      IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u)
  {S : Set D.Generator} (hanti : FlavourLevels.HasDomainAntichain D S)

include hp hp' hk hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hanti in
/-- **The inputs of the continuation map** on a set with a domain antichain. -/
theorem mapInputs :
    DiscLevels.MapInputs D.lower D.upper (D.w m) J₀ J₁ (familyPoints K) S where
  finite x hx y hy n := by
    obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
    refine DiscLevels.finite_of_exponent_antichain (T := Point (familyPoints K) x y)
      (fun t => exponent D.lower D.upper w t.1.1)
      (finite_familyPoints hk A hp hp' hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hw x y)
      (fun t => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n)
      fun t t' ht ht' => A.exponent_eq_of_le hk m hw hanti hx hy t.1.2 t'.1.2
        (fun i r hr => nonneg_familyPoints A hK ⟨_, t.2.2⟩ (A.mem_offCurves_of_range_eq hw i) hr)
        (fun i r hr => nonneg_familyPoints A hK ⟨_, t'.2.2⟩ (A.mem_offCurves_of_range_eq hw i) hr)
        ht ht'
  nonneg _ _ _ hne _ hn := nonneg_familyPoints A hK hne (D.w_notMem m) hn
  ends := natCard_familyEnds_eq_zero hk A hp hp' hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg

include hp hp' hk hJ₀ hr₀ hjoin hK hanti in
/-- At multiplicity zero only the constant goes from a generator of the set to itself. -/
theorem natCard_counted_self_zero {x : Gen D.lower D.upper} (hx : x ∈ S) :
    Nat.card (DiscLevels.Counted (A := Point (familyPoints K)) (fun _ _ t => t.1.1)
      (D.w m) x x 0) = 1 := by
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hoff := A.mem_offCurves_of_range_eq hw
  have hcard := natCard_familyPoints_zero hk A hp hp' hJ₀ hr₀ hjoin hK hw x
  have hback : ∀ t : Point (familyPoints K) x x, exponent D.lower D.upper w t.1.1 = 0 →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 0 := fun t h => by
    obtain ⟨f, hf, hf0⟩ := Continuation.exists_nonneg_isDomain A hK t.2.2
    have hzero : ∀ i, f (w i) = 0 := fun i => by
      have := DFunLike.congr_fun h i
      rw [exponent_apply hoff ((hf _ (hoff i) _).2 rfl), Finsupp.coe_zero, Pi.zero_apply] at this
      have := hf0 _ (hoff i)
      omega
    refine (hf _ (D.w_notMem m) 0).2 ?_
    have hm : D.w m ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem m
    rw [offCurves_eq] at hm
    obtain ⟨z, hz, hzc⟩ := A.meetsEveryRegion (D.w m) hm
    obtain ⟨i, rfl⟩ : z ∈ range w := hw.symm ▸ hz
    rw [← hzero i, hf.eq_of_mem_connectedComponentIn (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) (D.w_notMem m) (by rwa [offCurves_eq])]
  obtain ⟨t₀, ht₀⟩ := (Nat.card_eq_one_iff_exists.1 hcard).choose
  rw [← hcard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun t => ⟨fun h => ?_, hback t⟩)
  have hle : exponent D.lower D.upper w t₀.1.1 ≤ exponent D.lower D.upper w t.1.1 :=
    ht₀.symm ▸ zero_le
  exact (A.exponent_eq_of_le hk m hw hanti hx hx t₀.1.2 t.1.2
    (fun i r hr => nonneg_familyPoints A hK ⟨_, t₀.2.2⟩ (hoff i) hr)
    (fun i r hr => nonneg_familyPoints A hK ⟨_, t.2.2⟩ (hoff i) hr) (hback t₀ ht₀) h hle).symm.trans
      ht₀

include hp hp' hk hJ₀ hr₀ hjoin hK hanti in
/-- Modulo two their number is one. -/
theorem pointCount_self_zero {x : Gen D.lower D.upper} (hx : x ∈ S) :
    DiscLevels.pointCount (familyPoints K) (D.w m) x x 0 = 1 := by
  rw [DiscLevels.pointCount, A.natCard_counted_self_zero hp hp' hk m hJ₀ hr₀ hjoin hK hanti hx,
    Nat.cast_one]

include hk hjoin hK in
omit [Fact (1 ≤ p)] in
/-- Let no class of index zero from a generator of the set to itself have a non-negative domain
with multiplicities in `N` at the basepoints, unless it vanishes.  Then the solutions of
multiplicity in `N` between generators of the set are constant or lower a weight. -/
theorem exists_weight_lt_of_nonempty (N : AddSubmonoid ℤ)
    (hN : ∀ x ∈ S, ∀ (φ : Cls D.lower D.upper x x) (f : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → (∀ i, f (D.w i) ∈ N) →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) →
        ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0) :
    ∃ wt : S → Set S, ∀ (x y : S), ∀ n ∈ N,
      Nonempty (DiscLevels.Counted (A := Point (familyPoints K)) (fun _ _ t => t.1.1)
        (D.w m) x.1 y.1 n) → (y = x ∧ n = 0) ∨ wt y < wt x := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  set T := offCurves (range ∘ D.lower) (range ∘ D.upper)
  let Below : S → S → Prop := fun x y => ∃ (φ : Cls D.lower D.upper x.1 y.1) (f : D.Surface → ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ (∀ i, f (D.w i) ∈ N) ∧
      (∀ q ∈ T, 0 ≤ f q) ∧ ∃ q ∈ T, f q ≠ 0
  have htrans : ∀ x y z, Below x y → Below y z → Below x z := by
    rintro x y z ⟨φ, f, hφ, hf, hfw, hf0, hf1⟩ ⟨ψ, g, hψ, hg, hgw, hg0, -⟩
    obtain ⟨h0, h1⟩ := PointedDiagram.nonneg_ne_zero_add hf0 hf1 hg0
    exact ⟨juxtapose φ ψ, f + g, (isMaslovIndex_juxtapose D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses x.1.2 y.1.2 z.1.2 hφ hψ _).2 (add_zero 0).symm,
      isDomain_juxtapose x.1.2 y.1.2 z.1.2 hf hg, fun i => N.add_mem (hfw i) (hgw i), h0, h1⟩
  have hirrefl : ∀ x, ¬ Below x x := fun x ⟨φ, f, hφ, hf, hfw, hf0, q, hq, hne⟩ =>
    hne (hN x.1 x.2 φ f hφ hf hfw hf0 q hq)
  refine ⟨fun x => {z | z = x ∨ Below x z}, fun x y n hn hex => ?_⟩
  obtain ⟨⟨⟨φ, hμ⟩, u, hu⟩, hφ⟩ := hex.some
  obtain ⟨f, hf, hf0⟩ := Continuation.exists_nonneg_isDomain A hK hu
  have hfn : n = f (D.w m) := (hf _ (D.w_notMem m) n).1 hφ
  by_cases h : ∃ q ∈ T, f q ≠ 0
  · have hxy' : Below x y :=
      ⟨φ, f, hμ, hf, fun i => by rw [Subsingleton.elim i m, ← hfn]; exact hn, hf0, h⟩
    refine Or.inr (lt_of_le_not_ge (fun z hz => Or.inr ?_) fun h => ?_)
    · rcases hz with rfl | hz
      · exact hxy'
      · exact htrans x y z hxy' hz
    · rcases h (Or.inl rfl : x ∈ {z | z = x ∨ Below x z}) with rfl | hyx
      · exact hirrefl x hxy'
      · exact hirrefl x (htrans x y x hxy' hyx)
  · push Not at h
    have hreg' := Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A hjoin hK hu
    exact Or.inl ⟨Subtype.ext (Subtype.ext (eq_const_of_continuation A.toNearlySymmetricData G
      (J := fun s t => K t s) hK
      (fun s t => congrFun (hjoin.apply_clamp le_rfl zero_le_one t).symm s) hu
      (EN.energy_ball_ne_top hreg'.1 hreg'.2) hf h).2), hfn.trans (h _ (D.w_notMem m))⟩

include hk hjoin hK in
omit [Fact (1 ≤ p)] in
/-- So the solutions of such a multiplicity with a number that is not zero modulo two are constant
or lower the weight. -/
theorem exists_weight_lt (N : AddSubmonoid ℤ)
    (hN : ∀ x ∈ S, ∀ (φ : Cls D.lower D.upper x x) (f : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → (∀ i, f (D.w i) ∈ N) →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) →
        ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0) :
    ∃ wt : S → Set S, ∀ (x y : S), ∀ n ∈ N,
      DiscLevels.pointCount (familyPoints K) (D.w m) x.1 y.1 n ≠ 0 →
        (y = x ∧ n = 0) ∨ wt y < wt x :=
  let ⟨wt, hwt⟩ := A.exists_weight_lt_of_nonempty hk m hjoin hK N hN
  ⟨wt, fun x y n hn hne => hwt x y n hn (Nat.card_ne_zero.1 fun h =>
    hne (by rw [DiscLevels.pointCount, h, Nat.cast_zero])).1⟩

include hp hp' hk hJ₀ hr₀ hJ₁ hr₁ hanti in
/-- Continuation gives an equivalence up to every multiplicity on the set, by coefficients that
come from classes of index zero. -/
theorem exists_isEquivUpTo_setCount_classes (hS : FlavourLevels.IsClassClosed D S) (N : ℕ) :
    ∃ f, FlavourLevels.IsEquivUpTo N (FlavourLevels.setCount D m J₀ S)
        (FlavourLevels.setCount D m J₁ S) f ∧
      ∀ (x y : S) (n : ℤ), f x y n ≠ 0 → ∃ φ : Cls D.lower D.upper x.1 y.1,
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n := by
  classical
  obtain ⟨K, hjoin, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hN := A.mapInputs hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hanti
  obtain ⟨wt, hwt⟩ := A.exists_weight_lt hk m hjoin hK ⊥ hanti.eq_zero
  have := D.finite_generator
  have : Finite S := Subtype.finite
  have : Finite Flavour.hat.levels := (Set.finite_singleton (0 : ℤ)).to_subtype
  set F : S → S → ℤ → ZMod 2 :=
    fun a b => DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1 with hF
  have hf : ∀ x y n, n < 0 → F x y n = 0 := fun _ _ _ hn => hN.pointCount_of_neg _ _ hn
  have hnn : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → ∀ (x y : Gen D.lower D.upper) (φ : Cls D.lower D.upper x y),
        (Orbits D.lower D.upper J φ).Nonempty → ∀ n,
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n → 0 ≤ n := by
    rintro J hJ x y φ ⟨-, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m) hn
  have hconv : FlavourLevels.convolve F (FlavourLevels.setCount D m J₁ S) =
      FlavourLevels.convolve (FlavourLevels.setCount D m J₀ S) F :=
    funext fun x => funext fun y => funext fun n =>
      (hN.convolve_comm D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (D.w_notMem m)
        (fun a b ha hc => (hS a b hc).1 ha)
        (fun a ha b hb r => A.finite_levelDisc hp hp' hJ₀ hr₀ hk m hw hanti ha hb r)
        (fun a ha b hb r => A.finite_levelDisc hp hp' hJ₁ hr₁ hk m hw hanti ha hb r)
        (hnn hJ₀) (hnn hJ₁) x y n).symm
  refine ⟨F, FlavourLevels.IsEquivUpTo.of_convolve_eq hf hconv ?_, fun x y n hne => ?_⟩
  swap
  · obtain ⟨⟨t, ht⟩⟩ := (Nat.card_ne_zero.1 fun h => hne (by
      rw [hF]; simp only [DiscLevels.pointCount]; rw [h, Nat.cast_zero])).1
    exact ⟨t.1.1, t.1.2, ht⟩
  have hcoef : ∀ (p q : S × Flavour.hat.levels),
      levelMap F Flavour.hat.levels (Finsupp.single p 1) q = F p.1 q.1 0 := by
    rintro ⟨x, ⟨i, rfl⟩⟩ ⟨y, ⟨j, rfl⟩⟩
    rw [FlavourLevels.levelMap_single_apply (FlavourLevels.isSummable_hat_plus hf).1, one_mul,
      sub_self]
  obtain ⟨g, hfg, hgf, -⟩ := exists_inverse_of_unipotent (levelMap F Flavour.hat.levels)
    (fun q => wt q.1) (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun q => (hcoef q q).trans
      (A.pointCount_self_zero hp hp' hk m hJ₀ hr₀ hjoin hK hanti q.1.2))
    (fun q r hne hrq =>
      ((hwt q.1 r.1 0 (zero_mem _) fun e => hne ((hcoef q r).trans e))).resolve_left
      fun e => hrq (Prod.ext e.1 (Subtype.ext (r.2.2.trans q.2.2.symm))))
    fun _ _ _ => trivial
  have hFg : ∀ w, levelMap F Flavour.hat.levels (g w) = w := fun w => LinearMap.congr_fun hfg w
  have hgF : ∀ w, g (levelMap F Flavour.hat.levels w) = w := fun w => LinearMap.congr_fun hgf w
  have hhat := FlavourLevels.levelMap_hat_comm
    fun x y => congrFun (congrFun (congrFun hconv x) y) 0
  refine ⟨fun v _ ⟨e, he⟩ => ⟨g e, ?_⟩, fun w hw => ⟨g w, ?_, 0, ?_⟩⟩
  · rw [← hgF v, ← he,
      ← hgF (levelMap (FlavourLevels.setCount D m J₀ S) Flavour.hat.levels (g e)), ← hhat, hFg]
  · rw [← hgF (levelMap (FlavourLevels.setCount D m J₀ S) Flavour.hat.levels (g w)), ← hhat, hFg,
      hw, map_zero]
  · rw [hFg, sub_self, map_zero]

include hp hp' hk hJ₀ hr₀ hJ₁ hr₁ hanti in
/-- Continuation gives an equivalence up to every multiplicity on the set that passes degrees, as
its coefficients come from classes of index zero. -/
theorem exists_isEquivUpTo_setCount_passesDegrees (hS : FlavourLevels.IsClassClosed D S) (N : ℕ) :
    ∃ f, FlavourLevels.IsEquivUpTo N (FlavourLevels.setCount D m J₀ S)
        (FlavourLevels.setCount D m J₁ S) f ∧
      FlavourLevels.PassesDegrees (FlavourLevels.setDegree D S)
        (FlavourLevels.setDegree D S) f := by
  obtain ⟨f, hf, hcls⟩ :=
    A.exists_isEquivUpTo_setCount_classes hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hanti hS N
  refine ⟨f, hf, FlavourLevels.passesDegrees_of_degree (fun _ _ _ h => h.symm)
    (fun _ _ _ _ _ h h' => h.trans h') fun x y n hne => ?_⟩
  obtain ⟨φ, hμ, hn⟩ := hcls x y n hne
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  exact ⟨φ, 0, fun _ => n, hμ, fun i => by rwa [Subsingleton.elim i m], by
    simp [maslovDifference, hk]⟩

include hp hp' hk hJ₀ hr₀ hJ₁ hr₁ hanti in
/-- **Two regular paths of one choice of data have equivalent counts** on the set, up to every
multiplicity, by maps that pass degrees. -/
theorem areDegreeEquivalentUpTo_setCount (hS : FlavourLevels.IsClassClosed D S) (N : ℕ) :
    FlavourLevels.AreDegreeEquivalentUpTo N (FlavourLevels.setDegree D S)
      (FlavourLevels.setDegree D S) (FlavourLevels.setCount D m J₀ S)
      (FlavourLevels.setCount D m J₁ S) :=
  ⟨A.exists_isEquivUpTo_setCount_passesDegrees hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hanti hS N,
    A.exists_isEquivUpTo_setCount_passesDegrees hp hp' hk m hJ₁ hr₁ hJ₀ hr₀ hanti hS N⟩

end AnalyticData

namespace FlavourLevels

/-- **A set of generators is plus equivalent to itself**: the counts on a set closed under classes
with a domain antichain, at regular paths of any data of a diagram with one basepoint, are
equivalent up to every multiplicity. -/
theorem arePlusEquivalentOn_refl {D : PointedDiagram} (hk : D.k = 1) {S : Set D.Generator}
    (hS : IsClassClosed D S) (hanti : HasDomainAntichain D S) : ArePlusEquivalentOn D S D S := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have := D.finite_generator
  have : Finite S := Subtype.finite
  intro A A' J J' hJ hJ' m m' N
  rw [Subsingleton.elim m' m]
  refine A.rel_of_two_data A'
    (fun K => D.IsMinusRegular 3 K)
    (R := fun K K' => AreDegreeEquivalentUpTo N (setDegree D S) (setDegree D S)
      (setCount D m K S) (setCount D m K' S))
    (fun K L P h h' => h.trans h' (setCount_of_neg m K S) (setCount_of_neg m L S)
      (setCount_of_neg m P S))
    (fun K K' h h' hr hr' =>
      A.areDegreeEquivalentUpTo_setCount hp ENNReal.ofNat_ne_top hk m h hr h' hr' hanti hS N)
    (fun K K' h h' hr hr' =>
      A'.areDegreeEquivalentUpTo_setCount hp ENNReal.ofNat_ne_top hk m h hr h' hr' hanti hS N)
    (fun B _ => ?_) hJ.1 hJ.2 hJ'.1 hJ'.2
  obtain ⟨G, hG, hGd, hGP⟩ := AnalyticData.holdsForGenericPath_isMinusRegular
    B hp ENNReal.ofNat_ne_top
  exact ⟨G, hG, hGd, fun K hK => (hGP K hK).2⟩

/-- **A diagram is plus equivalent to itself**: the counts at regular paths of any data of an
admissible diagram with one basepoint are equivalent up to every multiplicity. -/
theorem arePlusEquivalent_refl {D : PointedDiagram} (hk : D.k = 1) (hadm : D.IsAdmissible) :
    ArePlusEquivalent D D :=
  arePlusEquivalentOn_refl hk (isClassClosed_univ D) (hasDomainAntichain_of_isAdmissible hadm univ)

end FlavourLevels

end FloerAnalysis
