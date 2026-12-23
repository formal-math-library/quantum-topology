/-
A table of regions that are lenses in pairs: the diagram is nice and its hat differential zero.
-/
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts
import Canon.Lemmas.FloerAnalysis.HS.RegionTable
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Mathlib.Data.Fintype.BigOperators

/-!
# Tables of lenses

In a table of regions two opposite quarters at some crossings are the two lenses of a pair, and
the other crossings have no quarter in a listed region.  Then the diagram is nice, and exchanging
the two lenses of every pair keeps the corners and the index of a combination of lenses.  So the
positive domains of index one come in pairs: where the path counts as in a nice diagram, the
differential vanishes.

## Main results

* `FloerAnalysis.Isotopy.LensTable.quarterValue_sums`: the sums around the crossings.
* `FloerAnalysis.Isotopy.LensTable.isNiceDiagram`: niceness.
* `FloerAnalysis.Isotopy.LensTable.hatDifferential_eq_zero`: the differential.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The sum of the values at the two lenses of a band. -/
def pairValue {ι : Type*} (v : ι × Bool → ℤ) (i : ι) : ℤ :=
  v (i, true) + v (i, false)

/-- Exchanging the two lenses keeps the sum. -/
theorem pairValue_swap {ι : Type*} (v : ι × Bool → ℤ) (i : ι) :
    pairValue (fun n : ι × Bool => v (n.1, !n.2)) i = pairValue v i := by
  simp [pairValue, add_comm]

namespace LensTable

section Table

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Set S}
  {W : Set S} {ι C : Type*} {T : RegionTable a b W (ι × Bool) C} {e : ι × Bool → C}
  (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))

include he in
/-- The alternating sum and the sum of the values around the corner of a pair of lenses. -/
theorem quarterValue_sums (v : ι × Bool → ℤ) (c : ι × Bool) :
    T.quarterValue v (e c) 0 - T.quarterValue v (e c) 1 + T.quarterValue v (e c) 2 -
        T.quarterValue v (e c) 3 = (if c.2 then 1 else -1) * pairValue v c.1 ∧
      ∑ j : ZMod 4, T.quarterValue v (e c) j = pairValue v c.1 := by
  obtain ⟨i, s⟩ := c
  have hs : ∑ j : ZMod 4, T.quarterValue v (e (i, s)) j =
      T.quarterValue v (e (i, s)) 0 + T.quarterValue v (e (i, s)) 1 +
        T.quarterValue v (e (i, s)) 2 + T.quarterValue v (e (i, s)) 3 :=
    Fin.sum_univ_four fun j => T.quarterValue v (e (i, s)) j
  rw [hs]
  have h : ∀ j, T.quarterValue v (e (i, s)) j =
      ((lensQuarter s j).map (Prod.mk i)).elim 0 v := fun j => by
    rw [RegionTable.quarterValue, he]
  cases s
  · simp only [h, show lensQuarter false 0 = none from rfl,
      show lensQuarter false 1 = some true from rfl, show lensQuarter false 2 = none from rfl,
      show lensQuarter false 3 = some false from rfl, Option.map_some, Option.map_none,
      Option.elim_some, Option.elim_none, pairValue, Bool.false_eq_true, if_false]
    constructor <;> ring
  · simp only [h, show lensQuarter true 0 = some true from rfl,
      show lensQuarter true 1 = none from rfl, show lensQuarter true 2 = some false from rfl,
      show lensQuarter true 3 = none from rfl, Option.map_some, Option.map_none,
      Option.elim_some, Option.elim_none, pairValue, if_true]
    constructor <;> ring

variable (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none)
include he hne

/-- A lens has two corners. -/
theorem corners_eq (hinj : Injective e) (n : ι × Bool) : T.corners n = 2 := by
  obtain ⟨i, t⟩ := n
  rw [RegionTable.corners, show {f : C × ZMod 4 | T.quarter f.1 f.2 = some (i, t)} =
      {(e (i, true), if t then 0 else 2), (e (i, false), if t then 1 else 3)} from ?_,
    ncard_pair fun h => by simpa using hinj (congrArg Prod.fst h)]
  have key : ∀ (s t : Bool) (j : ZMod 4), lensQuarter s j = some t ↔
      (s = true ∧ j = if t then 0 else 2) ∨ (s = false ∧ j = if t then 1 else 3) := by decide
  ext ⟨c, j⟩
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    by_cases hc : c ∈ range e
    · obtain ⟨⟨m, s⟩, rfl⟩ := hc
      simp only [he, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨t', ht', rfl, rfl⟩ := h
      rcases (key s t' j).1 ht' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rw [hne c hc] at h
      exact nomatch h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp only [he, Option.map_eq_some_iff, Prod.mk.injEq]
    exacts [⟨t, (key _ _ _).2 (Or.inl ⟨rfl, rfl⟩), trivial, rfl⟩,
      ⟨t, (key _ _ _).2 (Or.inr ⟨rfl, rfl⟩), trivial, rfl⟩]

/-- Exchanging the lenses of every pair keeps alternating sums and means around the crossings. -/
theorem quarterValue_swap (v : ι × Bool → ℤ) (c : C) :
    (T.quarterValue (fun n => v (n.1, !n.2)) c 0 - T.quarterValue (fun n => v (n.1, !n.2)) c 1 +
        T.quarterValue (fun n => v (n.1, !n.2)) c 2 - T.quarterValue (fun n => v (n.1, !n.2)) c 3 =
      T.quarterValue v c 0 - T.quarterValue v c 1 + T.quarterValue v c 2 -
        T.quarterValue v c 3) ∧
      ∑ j, T.quarterValue (fun n => v (n.1, !n.2)) c j = ∑ j, T.quarterValue v c j := by
  by_cases hc : c ∈ range e
  · obtain ⟨c, rfl⟩ := hc
    obtain ⟨h1, h2⟩ := quarterValue_sums he v c
    obtain ⟨h3, h4⟩ := quarterValue_sums he (fun n => v (n.1, !n.2)) c
    exact ⟨h3.trans ((congrArg _ (pairValue_swap v c.1)).trans h1.symm),
      h4.trans ((pairValue_swap v c.1).trans h2.symm)⟩
  · simp [RegionTable.quarterValue, hne c hc]

end Table

variable {D : PointedDiagram} {ι C : Type*}
  {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (ι × Bool) C}
  {e : ι × Bool → C} (hinj : Injective e)
  (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
  (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none)

include hinj he hne

/-- A table of lenses is one of a nice diagram. -/
theorem isNiceDiagram :
    IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
  T.isNiceDiagram fun n => Or.inl (corners_eq he hne hinj n)

variable [Fintype ι]

/-- **The differential of a table of lenses vanishes** at a path that counts as in a nice
diagram. -/
theorem hatDifferential_eq_zero
    (hindex : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (∃! μ : ℤ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) ∧
        ∀ (μ : ℤ) (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
          IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
            (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
              pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
              pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1)
    (hclass : Nonempty ι → ∀ (x y : D.Generator) (v : ι × Bool → ℤ), (∀ n, 0 ≤ v n) →
      DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) (T.spread v)
        x.1 y.1 →
      ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (T.spread v))
    (hpolygon : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) f,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hcounts : ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
              (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ = ∅)) :
    D.hatDifferential J = 0 := by
  classical
  refine Finsupp.lhom_ext fun x c => Finsupp.ext fun y => ?_
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply]
  suffices h : D.hatDifferential J (Finsupp.single x 1) y = 0 by simp [h]
  set σ : (ι × Bool → ℤ) → ι × Bool → ℤ := fun v n => v (n.1, !n.2)
  set IX : (ι × Bool → ℤ) → ℚ := fun v =>
    eulerMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v) +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v) x.1 +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v) y.1
  -- the points of a generator are crossings, each once
  have hpts : ∀ z : D.Generator, ∀ p ∈ SymmetricProductSpace.points z.1,
      (∃ c, (T.crossing c : D.Surface) = p) ∧ (SymmetricProductSpace.points z.1).count p ≤ 1 := by
    rintro ⟨_, ⟨P, hP, rfl⟩, Q, hQ, hQP⟩ p hp
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hQP
    rw [SymmetricProductSpace.points_mk] at hp
    obtain ⟨k, rfl⟩ : ∃ k, P k = p := by simpa [List.mem_ofFn] using hp
    refine ⟨(T.crossing.surjective ⟨P k, mem_iUnion.2 ⟨k, hP k⟩,
      mem_iUnion.2 ⟨τ k, (congrFun hτ k).symm ▸ hQ (τ k)⟩⟩).imp fun c hc =>
        congrArg Subtype.val hc, ?_⟩
    rw [DomainBoundary.count_points_mk, Finset.card_le_one]
    intro m hm m' hm'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hm'
    by_contra hmm
    exact Set.disjoint_left.1 (D.lower_disjoint hmm) (hP m) (hm.trans hm'.symm ▸ hP m')
  have hpm : ∀ (z : D.Generator) v,
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v) z.1 =
        ((SymmetricProductSpace.points z.1).map
          (pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) (T.spread v))).sum :=
    fun _ _ => rfl
  have hσcross : ∀ v c,
      CornerChart.alternatingSum (T.spread (σ v)) (CornerChart.onUniv (T.chart c)) =
      CornerChart.alternatingSum (T.spread v) (CornerChart.onUniv (T.chart c)) ∧
        pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) (T.spread (σ v)) (T.crossing c) =
          pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) (T.spread v) (T.crossing c) :=
    fun v c => by
    obtain ⟨h1, h2⟩ := quarterValue_swap he hne v c
    rw [T.alternatingSum_eq, T.alternatingSum_eq, T.pointMeasureAt_eq, T.pointMeasureAt_eq, h2]
    exact ⟨h1, rfl⟩
  have hσIX : ∀ v, IX (σ v) = IX v := fun v => by
    have hE : eulerMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread (σ v)) =
        eulerMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v) := by
      rw [T.eulerMeasure_eq, T.eulerMeasure_eq]
      simp only [corners_eq he hne hinj]
      exact (Finset.sum_congr rfl fun n _ => by obtain ⟨i, s⟩ := n; cases s <;> rfl).trans
        (Equiv.sum_comp ((Equiv.refl ι).prodCongr (Equiv.swap false true))
        fun n => (v n : ℚ) * (1 - ((2 : ℕ) : ℚ) / 4))
    have hP : ∀ z : D.Generator,
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread (σ v)) z.1 =
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v) z.1 := fun z => by
      rw [hpm, hpm]
      refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
      obtain ⟨c, rfl⟩ := (hpts z p hp).1
      exact (hσcross v c).2
    simp only [IX, hE, hP]
  have hIX0 : IX 0 = 0 := by
    have hz : ∀ z : D.Generator, ∀ q ∈ (SymmetricProductSpace.points z.1).map
        (pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) (T.spread 0)), q = 0 := fun z q hq => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
      obtain ⟨c, rfl⟩ := (hpts z p hp).1
      rw [T.pointMeasureAt_eq]
      have hq0 : ∀ j, T.quarterValue 0 c j = 0 := fun j => by
        rw [RegionTable.quarterValue]
        cases T.quarter c j <;> rfl
      simp [hq0]
    simp only [IX, hpm, Multiset.sum_eq_zero (hz x), Multiset.sum_eq_zero (hz y), T.eulerMeasure_eq]
    simp
  set P : Set (ι × Bool → ℤ) := {v | (∀ n, 0 ≤ v n) ∧ DomainBoundary.HasCorners
    (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) (T.spread v) x.1 y.1 ∧ IX v = 1}
  have hnn : ∀ v, (∀ n, 0 ≤ v n) → ∀ z : D.Generator,
      0 ≤ pointMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v) z.1 := fun v hv z => by
    rw [hpm]
    refine Multiset.sum_nonneg fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨c, rfl⟩ := (hpts z p hp).1
    rw [T.pointMeasureAt_eq]
    refine div_nonneg ?_ (by norm_num)
    refine Int.cast_nonneg_iff.2 (Finset.sum_nonneg fun j _ => ?_)
    rcases h : T.quarter c j with _ | n <;> simp [RegionTable.quarterValue, h, hv]
  have hP : P.Finite := by
    refine (Set.Finite.pi (t := fun _ => Icc (0 : ℤ) 2) fun _ => finite_Icc _ _).subset
      fun v hv n _ => ⟨hv.1 n, ?_⟩
    have h1 : eulerMeasure (range ∘ D.lower) (range ∘ D.upper) (T.spread v) ≤ 1 :=
      le_trans (le_trans (le_add_of_nonneg_right (hnn v hv.1 x))
        (le_add_of_nonneg_right (hnn v hv.1 y))) hv.2.2.le
    rw [T.eulerMeasure_eq] at h1
    simp only [corners_eq he hne hinj] at h1
    have h2 := (Finset.single_le_sum (f := fun n => (v n : ℚ) * (1 - ((2 : ℕ) : ℚ) / 4))
      (fun n _ => mul_nonneg (Int.cast_nonneg_iff.2 (hv.1 n)) (by norm_num))
      (Finset.mem_univ n)).trans h1
    norm_num at h2
    have h3 : (v n : ℚ) ≤ 2 := by linarith
    exact_mod_cast h3
  let _ : Fintype ↥P := hP.fintype
  have hmem : ∀ v ∈ P, σ v ∈ P := fun v hv => by
    refine ⟨fun n => hv.1 _, fun p hp => ?_, (hσIX v).trans hv.2.2⟩
    obtain ⟨c, hc⟩ := T.crossing.surjective ⟨p, hp⟩
    obtain rfl : (T.crossing c : D.Surface) = p := congrArg Subtype.val hc
    refine ⟨T.chart c, T.straightening c, T.axes c, (hσcross v c).1.trans ?_⟩
    exact DomainBoundary.HasCorners.alternatingSum_eq hv.2.1 (T.spread_constant v) hp one_ne_zero
      (T.straightening c) (T.axes c)
  -- exchanging the two lenses of every pair has no fixed domain
  have hpairs : ((Fintype.card ↥P : ℕ) : ZMod 2) = 0 := by
    rw [← Finset.card_univ, Finset.cast_card]
    refine Finset.sum_involution (fun v _ => ⟨σ v.1, hmem v.1 v.2⟩) (fun v _ => by decide)
      (fun v _ _ hfix => ?_) (fun v _ => Finset.mem_univ _)
      fun v _ => Subtype.ext (funext fun n => congrArg v.1 (Prod.ext rfl (Bool.not_not n.2)))
    obtain ⟨hv0, hcor, hv1⟩ := v.2
    have hzero : v.1 = 0 := funext fun ⟨i, s⟩ => by
      have heq : v.1 (i, false) = v.1 (i, true) := congrFun (congrArg Subtype.val hfix) (i, true)
      have halt := DomainBoundary.HasCorners.alternatingSum_eq hcor (T.spread_constant v.1)
        (T.crossing (e (i, true))).2 one_ne_zero (T.straightening _) (T.axes _)
      rw [T.alternatingSum_eq, (quarterValue_sums he v.1 (i, true)).1] at halt
      have hle : ∀ z : D.Generator,
          (SymmetricProductSpace.points z.1).count (T.crossing (e (i, true)) : D.Surface) ≤ 1 :=
        fun z => if h : (T.crossing (e (i, true)) : D.Surface) ∈ SymmetricProductSpace.points z.1
          then (hpts z _ h).2 else by simp [Multiset.count_eq_zero.2 h]
      have hx := hle x
      have hy := hle y
      simp only [pairValue, if_true, one_mul] at halt
      cases s <;> simp only [Pi.zero_apply] <;> omega
    rw [hzero] at hv1
    exact zero_ne_one (hIX0.symm.trans hv1)
  rw [← hpairs]
  refine hatDifferential_single_apply_eq_card D (hcounts _ _) (hindex _ _)
    (fun v : ↥P => T.spread v.1) (fun v => ?_) (fun v v' heq => ?_) ?_
  · obtain ⟨hv0, hcor, hv1⟩ := v.2
    have hi : Nonempty ι := by
      by_contra hno
      rw [not_nonempty_iff] at hno
      rw [show v.1 = 0 from funext fun n => isEmptyElim n.1] at hv1
      exact zero_ne_one (hIX0.symm.trans hv1)
    have hw : ∀ m, T.spread v.1 (D.w m) = 0 := fun m =>
      T.spread_eq_zero _ (mem_range_self m) (mem_connectedComponentIn (D.w_notMem m))
    obtain ⟨φ, hφ⟩ := hclass hi x y v.1 hv0 hcor
    have hwf : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ := (hφ.isWFree_iff D.w_notMem).2 hw
    obtain ⟨⟨μ, hμ, -⟩, hform⟩ := hindex _ _ φ
    obtain rfl : μ = 1 := by exact_mod_cast (hform μ _ hμ hφ).trans hv1
    refine ⟨φ, hφ, hwf, hμ, hpolygon _ _ φ _ hφ hwf hμ fun p _ => ?_⟩
    simp only [RegionTable.spread]
    split_ifs
    exacts [hv0 _, le_rfl]
  · refine Subtype.ext (funext fun n => ?_)
    obtain ⟨p, hp⟩ := T.region_nonempty n
    have := heq (RegionTable.mem_offCurves (T.region_mem n) hp)
    rwa [T.spread_apply _ hp, T.spread_apply _ hp] at this
  · intro φ f hf hwf hμ hpoly
    have hconst : ∀ z ∉ curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper),
        ∀ w ∈ connectedComponentIn
            (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ z, f w = f z :=
      fun z hz w hw =>
      hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
        (fun k => (D.isClosed_circles k).2) hz hw
    have heq := T.eqOn_spread hconst (forall_mem_range.2 ((hf.isWFree_iff D.w_notMem).1 hwf))
    set v := fun n => regionValue f (T.region n)
    have hfv : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (T.spread v) := fun p hp n => by
      rw [← heq hp]; exact hf p hp n
    refine ⟨⟨v, fun n => ?_,
      hfv.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses,
      ((hindex _ _ φ).2 1 _ hμ hfv).symm.trans Int.cast_one⟩, heq⟩
    obtain ⟨p, hp⟩ := T.region_nonempty n
    have hpo := RegionTable.mem_offCurves (T.region_mem n) hp
    rw [← T.spread_apply v hp, ← heq hpo]
    rcases hpoly with h | h <;> rcases h.2.1 p hpo with h' | h' <;> simp [h']

end LensTable

end FloerAnalysis.Isotopy
