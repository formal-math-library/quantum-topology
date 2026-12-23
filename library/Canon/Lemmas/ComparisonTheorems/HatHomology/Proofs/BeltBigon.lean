/-
The bigon between two circles through which other circles pass.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.EulerSubfamily
import Canon.Lemmas.ComparisonTheorems.HatHomology.RoundPair
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.SubfamilyPolygon
import Canon.Lemmas.FloerAnalysis.BP.ClassCalculus
import Canon.Lemmas.FloerAnalysis.BP.FingerOutside
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerBigons
import Canon.Lemmas.FloerAnalysis.HS.SideDomains
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.NICE.PolygonModel

/-!
# Bigons with circles that pass through them

An embedded closed disc with one side on a lower and one on an upper circle of a diagram carries a
class of index one, also when other circles pass through it: they do not change the Euler measure.

So two circles that are round in a ring, the second of them with fingers through other circles, have
a bigon of index one.

## Main results

* `ComparisonTheorems.HatHomology.isMaslovIndex_of_bigon`: the index of an embedded bigon.
* `ComparisonTheorems.HatHomology.IsRoundPair.exists_bigon`: the bigon of a round pair with fingers.
-/

open Set Metric Filter Topology Function HeegaardFloer SymmetricProductSpace Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP

/-- One lower and one upper circle of a diagram. -/
def circlePair (D : PointedDiagram) (i j : Fin D.d) : Cells.CurvePair D.Surface 1 where
  curve c := if c then fun _ => D.upper j else fun _ => D.lower i
  isCurveFamily c := by
    cases c
    exacts [isCurveFamily_comp D.isCurveFamily_lower (injective_of_subsingleton fun _ => i),
      isCurveFamily_comp D.isCurveFamily_upper (injective_of_subsingleton fun _ => j)]
  crosses := fun _ _ => D.crosses i j

/-- **The index of an embedded bigon** is one, also when other circles pass through it. -/
theorem isMaslovIndex_of_bigon {D : PointedDiagram} {e : ℂ → D.Surface}
    (he : ContinuousOn e (closedBall 0 1)) (hinj : InjOn e (closedBall 0 1)) {i j : Fin D.d}
    (hin : ∀ ζ ∈ ball (0 : ℂ) 1, e ζ ∉ range (D.lower i) ∪ range (D.upper j))
    (hon : ∀ ζ ∈ sphere (0 : ℂ) 1, e ζ ∈ range (D.lower i) ∪ range (D.upper j))
    {p q : D.Surface} (hpq : range (D.lower i) ∩ range (D.upper j) = {p, q}) (hne : p ≠ q)
    (hp : p ∈ e '' closedBall 0 1) (hq : q ∈ e '' closedBall 0 1) {R : Multiset D.Surface}
    (hR : ∀ r ∈ R, r ∉ e '' closedBall 0 1) {x y : D.Generator} (hx : points x.1 = p ::ₘ R)
    (hy : points y.1 = q ::ₘ R)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hφ : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ ((e '' ball 0 1).indicator 1)) :
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 := by
  classical
  have : Nonempty D.Surface := ⟨p⟩
  set G := e '' ball (0 : ℂ) 1
  set K := e '' closedBall (0 : ℂ) 1
  set f : D.Surface → ℤ := G.indicator 1
  have hGo : IsOpen G := (isOpen_image_ball_and_ne_univ he hinj).1
  have hKc : IsClosed K := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn he).isClosed
  have hGK : G ⊆ K := image_mono ball_subset_closedBall
  have hK : ∀ z ∈ K, z ∉ range (D.lower i) ∪ range (D.upper j) → z ∈ G := by
    rintro _ ⟨ζ, hζ, rfl⟩ hz
    rcases (mem_closedBall.1 hζ).lt_or_eq with h | h
    exacts [mem_image_of_mem e h, absurd (hon ζ h) hz]
  have hG : ∀ z ∈ G, z ∉ range (D.lower i) ∪ range (D.upper j) := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hin ζ hζ
  have hloc : ∀ z ∉ range (D.lower i) ∪ range (D.upper j), ∀ᶠ w in 𝓝 z, f w = f z := fun z hz => by
    by_cases h : z ∈ G
    · filter_upwards [hGo.mem_nhds h] with w hw
      simp [f, h, hw]
    · filter_upwards [hKc.isOpen_compl.mem_nhds fun h' => h (hK z h' hz)] with w hw
      simp [f, h, show w ∉ G from fun h' => hw (hGK h')]
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  suffices h : (μ : ℚ) = 1 by
    rwa [show μ = 1 by exact_mod_cast h] at hμ
  set Q := circlePair D i j
  have hι : ∀ c k, Q.curve c k = (Cells.cellPair D).curve c (if c then j else i) := fun c k => by
    cases c <;> rfl
  have hQ : Q.crossings = {p, q} := by
    rw [← hpq]
    ext z
    simp [Q, circlePair, Cells.CurvePair.crossings, Cells.CurvePair.union, curveUnion]
  have hQoff : Q.off = (range (D.lower i) ∪ range (D.upper j))ᶜ := by
    ext z
    simp [Q, circlePair, Cells.CurvePair.mem_off_iff, Cells.CurvePair.union, curveUnion]
  have hreg : Q.IsRegionConstant f := fun z _ w hw =>
    eq_of_mem_connectedComponentIn (fun o ho => hloc o (hQoff.le ho)) hw
  -- the rest of the ends is off the two circles
  have hrest : ∀ {z : D.Generator} {o : D.Surface}, points z.1 = o ::ₘ R → o = p ∨ o = q →
      ∀ r ∈ R, r ∉ range (D.lower i) ∧ r ∉ range (D.upper j) := by
    intro z o hz ho r hr
    have hoK : o ∈ K := ho.elim (fun h => h ▸ hp) fun h => h ▸ hq
    have hoc : o ∈ range (D.lower i) ∩ range (D.upper j) := hpq ▸ ho
    have hor : ∀ {c : Bool} {k : Fin D.d}, o ∈ (Cells.cellPair D).circles c k →
        r ∉ (Cells.cellPair D).circles c k := fun hoc hrc => hR r hr
      (Cells.CurvePair.eq_of_mem_points_circle (P := Cells.cellPair D) z.2
        (hz ▸ Multiset.mem_cons_self o R) (hz ▸ Multiset.mem_cons_of_mem hr) hoc hrc ▸ hoK)
    exact ⟨hor (c := false) hoc.1, hor (c := true) hoc.2⟩
  have hmeasure : ∀ {z : D.Generator} {o : D.Surface}, points z.1 = o ::ₘ R → o = p ∨ o = q →
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f z.1 =
        pointMeasureAt (Q.circles false) (Q.circles true) f o := by
    intro z o hz ho
    rw [pointMeasure, hz, Multiset.map_cons, Multiset.sum_cons,
      FloerTheory.BorderedUniqueness.Subfamily.pointMeasureAt_eq hι hreg (hQ ▸ ho),
      Multiset.sum_eq_zero, add_zero]
    · rfl
    · intro m hm
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hm
      have hrz : r ∈ points z.1 := hz ▸ Multiset.mem_cons_of_mem hr
      refine pointMeasureAt_eq_zero D (fun w hw => hloc w fun h => hw ?_)
        ⟨mem_iUnion.2 (mem_iUnion_of_mem_points z.2.1 hrz),
          mem_iUnion.2 (mem_iUnion_of_mem_points z.2.2 hrz)⟩ ?_
      · exact h.imp (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩
      · filter_upwards [hKc.isOpen_compl.mem_nhds (hR r hr)] with w hw
        exact indicator_of_notMem (fun h' => hw (hGK h')) _
  have heuler : eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f =
      1 - (pointMeasureAt (Q.circles false) (Q.circles true) f p +
        pointMeasureAt (Q.circles false) (Q.circles true) f q) := by
    have h1 := eulerMeasure_comp D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.contMDiff_lower D.contMDiff_upper (u := fun _ : Fin 1 => i) (v := fun _ => j)
      (injective_of_subsingleton _) (injective_of_subsingleton _) (x := x.1) (y := y.1) ?_ hφ
      fun z hz => hloc z (by simpa only [iUnion_const] using hz)
    · have hGr : G ∈ regions (Q.circles false) (Q.circles true) := by
        refine ⟨e 0, hQoff.ge (hG _ ⟨0, by simp, rfl⟩), ?_⟩
        refine connectedComponentIn_eq_of_clopen ?_ hGo (fun z hz => hQoff.ge (hG z hz)) ?_
          (mem_image_of_mem e (by simp))
        · exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ (he.mono ball_subset_closedBall)
        · exact fun z hz => hK z (closure_minimal hGK hKc hz.1) (hQoff.le hz.2)
      have h2 := HS.eulerMeasure_eq_sub_sum (κ := Unit) (R := fun _ => G) (v := fun _ => 1)
        (f := f) (fun _ => hGr) (injective_of_subsingleton _)
        (fun _ z hz => indicator_of_mem hz _) (fun z _ hz => ⟨(), by_contra fun h => hz
          (indicator_of_notMem h _)⟩) (X := {p, q}) fun z => by
            rw [Q.isCrossing_iff, hQ]
            simp
      rw [Cells.eulerCharacteristic_of_homeomorph_ball (nonempty_homeomorph_image
        (isCompact_closedBall (0 : ℂ) 1) he hinj ball_subset_closedBall), Finset.sum_pair hne] at h2
      rw [h1]
      exact h2.trans (by simp)
    · simp only [iUnion_const]
      have : ∀ {z : D.Generator} {o : D.Surface}, points z.1 = o ::ₘ R → o = p ∨ o = q →
          ∀ r ∈ points z.1, r ∈ range (D.lower i) ↔ r ∈ range (D.upper j) := by
        intro z o hz ho r hr
        rw [hz, Multiset.mem_cons] at hr
        rcases hr with rfl | hr
        · have : r ∈ range (D.lower i) ∩ range (D.upper j) := hpq ▸ ho
          exact iff_of_true this.1 this.2
        · exact iff_of_false (hrest hz ho r hr).1 (hrest hz ho r hr).2
      rintro r (hr | hr)
      exacts [this hx (Or.inl rfl) r hr, this hy (Or.inr rfl) r hr]
  rw [D.maslovIndex_eq_measures x y hμ hφ, hmeasure hx (Or.inl rfl), hmeasure hy (Or.inr rfl),
    heuler]
  ring

variable {D : PointedDiagram} {P : PairData D}

/-- **The class of an embedded bigon** of two new circles off the old upper ones, in one direction
or the other. -/
theorem exists_hasClass_of_bigon {e : ℂ → D.Surface} (he : ContinuousOn e (closedBall 0 1))
    (hinj : InjOn e (closedBall 0 1)) {t₀ t₁ : ℝ} (h01 : t₀ < t₁) (h10 : t₁ < t₀ + 2 * π)
    (ha : ∀ ζ ∈ closedBall (0 : ℂ) 1, e ζ ∈ range P.a ↔ ζ ∈ NICE.arc t₀ t₁)
    (hb : ∀ ζ ∈ closedBall (0 : ℂ) 1, e ζ ∈ range P.b ↔ ζ ∈ NICE.arc t₁ (t₀ + 2 * π))
    (hab : range P.a ∩ range P.b = {e (NICE.circlePoint t₀), e (NICE.circlePoint t₁)})
    (hu : ∀ i, Disjoint (e '' closedBall 0 1) (range (D.upper i))) (t : D.Generator) :
    HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d),
        e (NICE.circlePoint t₀))) (appendPoint ((t : SymmetricProductSpace D.Surface D.d),
        e (NICE.circlePoint t₁))) ((e '' ball 0 1).indicator 1) 1 ∨
      HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d),
        e (NICE.circlePoint t₁))) (appendPoint ((t : SymmetricProductSpace D.Surface D.d),
        e (NICE.circlePoint t₀))) ((e '' ball 0 1).indicator 1) 1 := by
  have hc : ∀ r, NICE.circlePoint r ∈ closedBall (0 : ℂ) 1 := fun r =>
    mem_closedBall_zero_iff.2 (NICE.norm_circlePoint r).le
  have harc : ∀ {r s : ℝ} {ζ}, ζ ∈ NICE.arc r s → ζ ∈ closedBall (0 : ℂ) 1 := fun h =>
    mem_closedBall_zero_iff.2 (NICE.norm_of_mem_arc h).le
  have hR : ∀ q ∈ points (t : SymmetricProductSpace D.Surface D.d), q ∉ e '' closedBall 0 1 := by
    intro q hq hqe
    obtain ⟨i, hi⟩ := mem_iUnion_of_mem_points t.2.2 hq
    exact disjoint_left.1 (hu i) hqe hi
  have hin : ∀ ζ ∈ ball (0 : ℂ) 1, e ζ ∉ range P.a ∪ range P.b := by
    rintro ζ hζ (h | h)
    · exact (mem_ball_zero_iff.1 hζ).ne
        (NICE.norm_of_mem_arc ((ha ζ (ball_subset_closedBall hζ)).1 h))
    · exact (mem_ball_zero_iff.1 hζ).ne
        (NICE.norm_of_mem_arc ((hb ζ (ball_subset_closedBall hζ)).1 h))
  have hon : ∀ ζ ∈ sphere (0 : ℂ) 1, e ζ ∈ range P.a ∪ range P.b := fun ζ hζ =>
    (NICE.mem_arc_or_mem_arc t₀ t₁ (mem_sphere_zero_iff_norm.1 hζ)).imp
      (ha ζ (sphere_subset_closedBall hζ)).2 (hb ζ (sphere_subset_closedBall hζ)).2
  have hne : e (NICE.circlePoint t₀) ≠ e (NICE.circlePoint t₁) := fun h =>
    NICE.circlePoint_ne h01 h10 (hinj (hc _) (hc _) h)
  have h₀ := mem_image_of_mem e (hc t₀)
  have h₁ := mem_image_of_mem e (hc t₁)
  rcases exists_class_of_embedded_bigon P.addPair he hinj
      (x := P.generatorEquiv (t, ⟨_, hab.ge (Or.inl rfl)⟩))
      (y := P.generatorEquiv (t, ⟨_, hab.ge (Or.inr rfl)⟩)) h01 h10 hR (points_appendPoint _)
      (points_appendPoint _) (i := 0) (j := 0) (fun ζ hζ => (ha ζ (harc hζ)).2 hζ)
      (fun ζ hζ => (hb ζ (harc hζ)).2 hζ)
      (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ => (ha ξ hξ).1)
      (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ => (hb ξ hξ).1)
      (f := (e '' ball 0 1).indicator 1) (fun q _ hq => indicator_of_mem hq _)
      (fun q _ hq => indicator_of_notMem (fun h => hq (image_mono ball_subset_closedBall h)) _)
    with ⟨φ, hφ⟩ | ⟨φ, hφ⟩
  · exact Or.inl ⟨φ, hφ, isMaslovIndex_of_bigon (D := P.addPair) he hinj (i := 0) (j := 0) hin hon
      hab hne h₀ h₁ hR (points_appendPoint _) (points_appendPoint _) hφ⟩
  · exact Or.inr ⟨φ, hφ, isMaslovIndex_of_bigon (D := P.addPair) he hinj (i := 0) (j := 0) hin hon
      (hab.trans (pair_comm _ _)) hne.symm h₁ h₀ hR (points_appendPoint _) (points_appendPoint _)
      hφ⟩

/-- **The bigon of two bent round circles.**  Two new circles that are round in a ring off the old
upper ones have two common points, and the tip of the second gives a class of index one from one to
the other, whatever else passes through the ring. -/
theorem exists_bigon {χ : ℂ → D.Surface} (hχ : ContinuousOn χ (closedBall 0 2 \ {0}))
    (hi : InjOn χ (closedBall 0 2 \ {0})) (ha : P.a = discCircle χ (-(1 / 2)))
    (hb : P.b = discCircle χ (1 / 2))
    (hu : ∀ i, Disjoint (χ '' (closedBall 0 2 \ {0})) (range (D.upper i))) :
    ∃ u v, u ≠ v ∧ range P.a ∩ range P.b = {u, v} ∧ ∀ t : D.Generator,
      HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), v))
        ((χ '' fingerTip).indicator 1) 1 := by
  obtain ⟨E, hE, hEi, hop, hcl, hsp⟩ := exists_fingerTip_disc
  have hπ := Real.pi_pos
  have hS : ∀ c : ℂ, ‖c‖ = 1 / 2 → sphere c 1 ⊆ closedBall 0 2 \ {0} := fun c hc =>
    (sphere_subset_ring hc).trans (sdiff_subset_sdiff_left ball_subset_closedBall)
  have hES : MapsTo E (closedBall 0 1) (closedBall 0 2 \ {0}) := fun ζ hζ => by
    have h := hcl.le (mem_image_of_mem E hζ)
    refine ⟨(ball_half_subset (c := 1 / 2) (by simp)).2.2 h.1, fun h0 => h.2 ?_⟩
    rw [mem_singleton_iff.1 h0, mem_ball_iff_norm]
    norm_num
  have hsph : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      (E ζ ∈ sphere (-(1 / 2) : ℂ) 1 ∨ E ζ ∈ sphere (1 / 2 : ℂ) 1) → ζ ∈ sphere (0 : ℂ) 1 := by
    intro ζ hζ h
    refine (mem_closedBall.1 hζ).eq_of_not_lt fun hlt => ?_
    obtain ⟨n1, n2⟩ := pieces_notMem_sphere (Or.inr (Or.inl (hop ▸ mem_image_of_mem E hlt)))
    exact h.elim n1 n2
  have harc : ∀ {r s : ℝ} {ζ}, ζ ∈ NICE.arc r s → ζ ∈ sphere (0 : ℂ) 1 := fun h =>
    mem_sphere_zero_iff_norm.2 (NICE.norm_of_mem_arc h)
  have hre := fun ζ (hζ : ζ ∈ sphere (0 : ℂ) 1) =>
    mem_arc_iff_re (α := π / 3) (by linarith) (by linarith) hζ
  have ha' : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      (χ ∘ E) ζ ∈ range P.a ↔ ζ ∈ NICE.arc (-(π / 3)) (π / 3) := by
    intro ζ hζ
    rw [ha, range_discCircle, comp_apply, hi.mem_image_iff (hS _ (by simp)) (hES hζ)]
    constructor
    · intro h
      have := hsph ζ hζ (Or.inl h)
      rwa [(hre ζ this).1, Real.cos_pi_div_three, ← (hsp ζ this).1]
    · intro h
      rwa [(hsp ζ (harc h)).1, ← Real.cos_pi_div_three, ← (hre ζ (harc h)).1]
  have hb' : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      (χ ∘ E) ζ ∈ range P.b ↔ ζ ∈ NICE.arc (π / 3) (-(π / 3) + 2 * π) := by
    intro ζ hζ
    rw [hb, range_discCircle, comp_apply, hi.mem_image_iff (hS _ (by simp)) (hES hζ),
      show -(π / 3) + 2 * π = 2 * π - π / 3 by ring]
    constructor
    · intro h
      have := hsph ζ hζ (Or.inr h)
      rwa [(hre ζ this).2, Real.cos_pi_div_three, ← (hsp ζ this).2]
    · intro h
      rwa [(hsp ζ (harc h)).2, ← Real.cos_pi_div_three, ← (hre ζ (harc h)).2]
  -- the ends of the two sides are the common points
  have hmem : ∀ r, NICE.circlePoint r ∈ closedBall (0 : ℂ) 1 := fun r =>
    mem_closedBall_zero_iff.2 (NICE.norm_circlePoint r).le
  have hne : E (NICE.circlePoint (-(π / 3))) ≠ E (NICE.circlePoint (π / 3)) := fun h =>
    NICE.circlePoint_ne (by linarith) (by linarith) (hEi (hmem _) (hmem _) h)
  have hend : ∀ r, r = -(π / 3) ∨ r = π / 3 →
      E (NICE.circlePoint r) ∈ ({crossPoint, -crossPoint} : Set ℂ) := by
    intro r hr
    have hc : NICE.circlePoint r ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.2 (NICE.norm_circlePoint r)
    have hre : (NICE.circlePoint r).re = 1 / 2 := by
      rw [NICE.circlePoint, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
      rcases hr with rfl | rfl
      exacts [Real.cos_neg _, rfl]
    exact sphere_inter_sphere.1.le ⟨(hsp _ hc).1.2 hre.ge, (hsp _ hc).2.2 hre.le⟩
  have hab : range P.a ∩ range P.b = {(χ ∘ E) (NICE.circlePoint (-(π / 3))),
      (χ ∘ E) (NICE.circlePoint (π / 3))} := by
    rw [ha, hb, range_discCircle, range_discCircle, ← hi.image_inter (hS _ (by simp))
      (hS _ (by simp)), sphere_inter_sphere.1, comp_apply, comp_apply, ← image_pair]
    congr 1
    rcases hend _ (Or.inl rfl) with h₀ | h₀ <;> rcases hend _ (Or.inr rfl) with h₁ | h₁
    · exact absurd (h₀.trans h₁.symm) hne
    · rw [h₀, mem_singleton_iff.1 h₁]
    · rw [mem_singleton_iff.1 h₀, h₁, pair_comm]
    · exact absurd (h₀.trans h₁.symm) hne
  set u : ↥(range P.a ∩ range P.b) := ⟨_, hab.ge (Or.inl rfl)⟩
  set v : ↥(range P.a ∩ range P.b) := ⟨_, hab.ge (Or.inr rfl)⟩
  have huv : (u : D.Surface) ≠ v := fun h => hne (hi (hES (hmem _)) (hES (hmem _)) h)
  have H := exists_hasClass_of_bigon (P := P) (hχ.comp hE hES) (hi.comp hEi hES)
    (by linarith) (by linarith) ha' hb' hab fun i => (hu i).mono_left
      (by rw [image_comp]; exact image_mono hES.image_subset)
  rw [image_comp, hop] at H
  by_cases hone : CornerChart.alternatingSum ((χ '' fingerTip).indicator 1) (pairFrame P u) = 1
  · refine ⟨u, v, huv, hab, fun t => (H t).resolve_right fun ⟨φ, hφ, _⟩ => ?_⟩
    have := (alternatingSum_pairFrame P t huv).2 ⟨φ, hφ⟩
    omega
  · exact ⟨v, u, huv.symm, hab.trans (pair_comm _ _), fun t => (H t).resolve_left
      fun ⟨φ, hφ, _⟩ => hone ((alternatingSum_pairFrame P t huv).1 ⟨φ, hφ⟩)⟩

/-- **The bigon of a round pair with fingers.**  Let a map `ψ` of the surface move the second of two
round circles, but neither the first nor the basepoints, the points of `z` and the upper circles.
Then a bigon from one common point to the other holds the new basepoint, but no old one and no point
of `z`. -/
theorem IsRoundPair.exists_bigon {z : Set D.Surface} {P₀ : PairData D} {φ : ℂ → D.Surface}
    (h : IsRoundPair z P₀ φ) {ψ : D.Surface → D.Surface} (hψ : Continuous ψ) (hi : Injective ψ)
    (ha : P.a = P₀.a) (hb : P.b = ψ ∘ P₀.b) (hp : P.p = P₀.p)
    (hfix : ∀ q ∈ insert P₀.p (range P₀.a ∪ (⋃ i, range (D.upper i)) ∪ range D.w ∪ z), ψ q = q) :
    ∃ u v, u ≠ v ∧ range P.a ∩ range P.b = {u, v} ∧ ∃ f : D.Surface → ℤ,
      f P.p = 1 ∧ (∀ m, f (D.w m) = 0) ∧ (∀ q ∈ z, f q = 0) ∧ ∀ t : D.Generator,
        HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
          (appendPoint ((t : SymmetricProductSpace D.Surface D.d), v)) f 1 := by
  obtain ⟨O, hO, hφ⟩ := h.isRing
  have hS : closedBall (0 : ℂ) 2 \ {0} ⊆ O \ {0} := sdiff_subset_sdiff_left hO
  have hmem : ∀ {q T}, ψ q = q → q ∈ (ψ ∘ φ) '' T → q ∈ φ '' T := by
    rintro q T hq ⟨w, hw, he⟩
    exact ⟨w, hw, hi (he.trans hq.symm)⟩
  obtain ⟨u, v, huv, hab, H⟩ := HatHomology.exists_bigon (P := P) (χ := ψ ∘ φ)
    (hψ.comp_continuousOn (hφ.contMDiffOn.continuousOn.mono hS)) (hi.comp_injOn (hφ.injOn.mono hS))
    (by
      rw [ha]
      funext c
      have := hfix (P₀.a c) (Or.inr (Or.inl (Or.inl (Or.inl (mem_range_self c)))))
      rw [← this, h.a_eq]
      rfl)
    (by rw [hb, h.b_eq]; rfl)
    fun i => disjoint_left.2 fun q hq hqi => disjoint_left.1 h.disjoint
      (hmem (hfix q (Or.inr (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hqi⟩)))))) hq)
      (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hqi⟩))))
  have htip : fingerTip ⊆ closedBall (0 : ℂ) 2 \ {0} := fun w hw => by
    refine ⟨pieces_subset.2.1 hw, fun h0 => hw.2 ?_⟩
    rw [mem_singleton_iff.1 h0, mem_closedBall_iff_norm]
    norm_num
  refine ⟨u, v, huv, hab, _, indicator_of_mem ?_ _, fun m => indicator_of_notMem (fun hm => ?_) _,
    fun q hq => indicator_of_notMem (fun hm => disjoint_left.1 h.disjoint
      (image_mono htip (hmem (hfix q (Or.inr (Or.inr hq))) hm)) (Or.inr hq)) _, H⟩
  · refine ⟨1, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_iff_norm]
      norm_num
    · rw [mem_closedBall_iff_norm]
      norm_num
    · rw [hp, comp_apply, ← h.p_eq, hfix _ (Or.inl rfl)]
  · replace hm := hmem (hfix _ (Or.inr (Or.inl (Or.inr (mem_range_self m))))) hm
    have he : D.w m = φ (-1) := by_contra fun hne => disjoint_left.1 h.disjoint
      (image_mono htip hm) (Or.inl (Or.inr ⟨mem_range_self m, hne⟩))
    rw [he, (hφ.injOn.mono hS).mem_image_iff htip (by simp)] at hm
    have := mem_ball_iff_norm.1 hm.1
    norm_num at this

end ComparisonTheorems.HatHomology
